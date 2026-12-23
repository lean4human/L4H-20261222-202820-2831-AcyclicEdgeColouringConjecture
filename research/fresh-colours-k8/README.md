# Four fresh colours are needed to repair the fixed XOR colouring of K₈

Keep the original XOR colour on every unchanged edge and use only fresh colours on changed edges. Under this rule, the minimum number of fresh colours is four. The four-colour repair is checked in Lean. The exclusion of three colours is a separate exhaustive computation.

The vertices are the integers 0 through 7, and the original colour of an edge is the bitwise XOR of its endpoints. Each of the fourteen affine two-planes contains three alternating four-cycles. Every edge in a plane belongs to two of those cycles, so at least two edges must change in each plane. Each edge lies in three planes. The changed set therefore has at least ten edges. With at most three fresh colours, its maximum degree is three and its cardinality is at most twelve.

The checker enumerates every edge subset of sizes ten through twelve. It rejects a subset if its degree exceeds three or if it misses an old bichromatic square. It tries all proper assignments of at most three fresh colours to the remaining subsets, modulo the names of the fresh colours. For each completed assignment it tests whether every two-colour subgraph is a forest.

| Changed edges | Subsets inspected | Pass degree and square tests |
| ---: | ---: | ---: |
| 10 | 13,123,110 | 0 |
| 11 | 21,474,180 | 4,032 |
| 12 | 30,421,755 | 2,352 |

All candidates failed the final test. The same checker verified a repair with four fresh colours, including preservation of the original colours on unchanged edges.

`FourFreshWitness.lean` checks the four-colour repair against the topic's definition of acyclic edge colouring. The Lean table numbers its eleven colours from zero, while the C++ table numbers them from one. The frozen target is at commit `0a903c188c48911141246916171ed68350486aa2` with digest `e2c01509f4656ec70fdfcc483101da15d2d28ad5241cd34adc9691613f0fb4eb`. Both witness declarations passed Lean 4.35.0 with trust zero and warnings as errors. Their axiom reports contain only standard axioms. The general conjecture allows arbitrary recolouring and remains open.

Run the finite checker from this directory.

```sh
clang++ -std=c++20 -O2 -Wall -Wextra -Werror verify.cpp -o /tmp/k8-fresh-colours
/tmp/k8-fresh-colours
```

To replay Lean, copy the frozen `lean/targets/proposition/Target.lean` and `FourFreshWitness.lean` to a temporary directory. From the topic's pinned Lean environment run the following with `work` set to that directory.

```sh
lake env sh -c '
  work="$1"
  export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
  lean --root="$work" --trust=0 -DwarningAsError=true -o "$work/Target.olean" "$work/Target.lean"
  lean --root="$work" --trust=0 -DwarningAsError=true "$work/FourFreshWitness.lean"
' sh "$work"
```

The incidence bound and Lean cycle-pruning proof build on the participant's earlier [two-fresh-colour checkpoint](https://github.com/chronoai-shining/L4H-20261222-202820-2831-AcyclicEdgeColouringConjecture/tree/43ac01ba8527ef5f1540bc5db7c38b8dc0d740a2/research/two-fresh-colours) and the [one-fresh-colour study](https://github.com/lean4human/L4H-20261222-202820-2831-AcyclicEdgeColouringConjecture/issues/2). The additions are offered under CC BY 4.0.
