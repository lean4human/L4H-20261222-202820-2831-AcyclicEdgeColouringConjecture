#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>

namespace {

using Mask = std::uint32_t;
constexpr unsigned vertexCount = 8;
constexpr unsigned edgeCount = 28;
constexpr unsigned oldColours = 7;
constexpr unsigned totalColours = 11;
using Colouring = std::array<unsigned, edgeCount>;

struct Graph {
    std::array<std::pair<unsigned, unsigned>, edgeCount> edges;
    std::array<std::array<unsigned, vertexCount>, vertexCount> index{};
    std::vector<Mask> originalSquares;

    Graph() {
        unsigned edge = 0;
        for (unsigned u = 0; u < vertexCount; ++u)
            for (unsigned v = u + 1; v < vertexCount; ++v) {
                edges[edge] = {u, v};
                index[u][v] = index[v][u] = edge++;
            }
        for (unsigned a = 1; a < vertexCount; ++a)
            for (unsigned b = a + 1; b < vertexCount; ++b)
                for (unsigned u = 0; u < vertexCount; ++u) {
                    const unsigned v = u ^ a;
                    const unsigned w = v ^ b;
                    const unsigned x = u ^ b;
                    if (u < v && u < w && u < x)
                        originalSquares.push_back((Mask{1} << index[u][v]) | (Mask{1} << index[v][w]) |
                                                  (Mask{1} << index[w][x]) | (Mask{1} << index[x][u]));
                }
    }
};

bool acyclic(const Graph& graph, const Colouring& colours) {
    for (unsigned a = 1; a <= totalColours; ++a)
        for (unsigned b = a + 1; b <= totalColours; ++b) {
            std::array<unsigned, vertexCount> parent;
            std::iota(parent.begin(), parent.end(), 0);
            const auto component = [&parent](unsigned v) {
                while (parent[v] != v) v = parent[v];
                return v;
            };
            for (unsigned e = 0; e < edgeCount; ++e) {
                if (colours[e] != a && colours[e] != b) continue;
                const auto [u, v] = graph.edges[e];
                const unsigned first = component(u), second = component(v);
                if (first == second) return false;
                parent[first] = second;
            }
        }
    return true;
}

bool admitsThreeColours(const Graph& graph, const std::vector<unsigned>& changed,
                       unsigned offset, unsigned introduced,
                       std::array<unsigned, vertexCount>& usedAt, Colouring& colours) {
    if (offset == changed.size()) return acyclic(graph, colours);
    const unsigned e = changed[offset];
    const auto [u, v] = graph.edges[e];
    // Fresh colour names are interchangeable. Introduce them in first-use order.
    for (unsigned c = 0; c < 3 && c <= introduced; ++c) {
        const unsigned bit = 1u << c;
        if ((usedAt[u] | usedAt[v]) & bit) continue;
        usedAt[u] |= bit;
        usedAt[v] |= bit;
        colours[e] = oldColours + 1 + c;
        if (admitsThreeColours(graph, changed, offset + 1,
                              introduced + (c == introduced), usedAt, colours))
            return true;
        usedAt[u] ^= bit;
        usedAt[v] ^= bit;
    }
    return false;
}

bool checkWitness(const Graph& graph, const Colouring& colours) {
    std::array<unsigned, vertexCount> usedAt{};
    for (unsigned e = 0; e < edgeCount; ++e) {
        const auto [u, v] = graph.edges[e];
        const unsigned c = colours[e];
        if (c < 1 || c > totalColours || (c <= oldColours && c != (u ^ v))) return false;
        const unsigned bit = 1u << c;
        if ((usedAt[u] | usedAt[v]) & bit) return false;
        usedAt[u] |= bit;
        usedAt[v] |= bit;
    }
    return acyclic(graph, colours);
}

} // namespace

int main() {
    const Graph graph;
    if (graph.originalSquares.size() != 42) return 2;
    Colouring original{};
    for (unsigned e = 0; e < edgeCount; ++e) {
        const auto [u, v] = graph.edges[e];
        original[e] = u ^ v;
    }

    // The incidence bound gives at least ten changes. Three fresh matchings give at most twelve.
    for (unsigned size = 10; size <= 12; ++size) {
        std::uint64_t visited = 0;
        std::uint64_t candidates = 0;
        for (Mask mask = (Mask{1} << size) - 1; mask < (Mask{1} << edgeCount);) {
            ++visited;
            std::array<unsigned, vertexCount> degree{};
            std::vector<unsigned> changed;
            for (Mask remaining = mask; remaining; remaining &= remaining - 1) {
                const unsigned e = std::countr_zero(remaining);
                const auto [u, v] = graph.edges[e];
                ++degree[u];
                ++degree[v];
                if (degree[u] > 3 || degree[v] > 3) break;
                changed.push_back(e);
            }
            if (changed.size() == size &&
                std::ranges::all_of(graph.originalSquares, [mask](Mask square) { return (mask & square) != 0; })) {
                ++candidates;
                std::array<unsigned, vertexCount> usedAt{};
                Colouring colours = original;
                if (admitsThreeColours(graph, changed, 0, 0, usedAt, colours)) {
                    std::cerr << "Unexpected repair with at most three fresh colours\n";
                    return 1;
                }
            }
            const Mask low = mask & (0 - mask);
            const Mask carry = mask + low;
            mask = carry | (((mask ^ carry) >> 2) / low);
        }
        std::cout << "changed=" << size << " subsets=" << visited << " candidates=" << candidates << '\n';
    }

    const Colouring fourFresh{
        8,9,10,4,11,6,7,10,2,5,9,7,11,11,6,7,8,5,9,6,5,4,8,10,3,3,2,1
    };
    if (!checkWitness(graph, fourFresh)) return 1;
    std::cout << "No repair with at most three fresh colours. The four-fresh-colour witness passed.\n";
}
