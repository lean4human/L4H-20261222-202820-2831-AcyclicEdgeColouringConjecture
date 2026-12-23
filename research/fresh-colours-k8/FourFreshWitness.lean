import Target
import Mathlib

namespace FourFreshColours

abbrev V := Fin 8
abbrev Edge := Sym2 V
def G : SimpleGraph V := ⊤


private def repairTable : V → V → Fin 11 :=
  ![![0,7,8,9,3,10,5,6],
    ![7,0,9,1,4,8,6,10],
    ![8,9,0,10,5,6,7,4],
    ![9,1,10,0,8,5,4,3],
    ![3,4,5,8,0,7,9,2],
    ![10,8,6,5,7,0,2,1],
    ![5,6,7,4,9,2,0,0],
    ![6,10,4,3,2,1,0,0]]

def repairColour : Edge → Fin 11 := Sym2.lift ⟨repairTable, by decide⟩

private theorem repairProper :
    ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → repairColour s(u,v) ≠ repairColour s(u,w) := by
  decide

private def prune (a b : Fin 11) (s : Finset V) : Finset V :=
  s.filter fun u =>
    2 ≤ (s.filter fun v => u ≠ v ∧ (repairColour s(u,v) = a ∨ repairColour s(u,v) = b)).card

private theorem prune_eight : ∀ a b : Fin 11,
    (prune a b)^[8] (Finset.univ : Finset V) = ∅ := by
  decide +kernel

private theorem support_survives {u : V} (p : G.Walk u u) (hp : p.IsCycle)
    {a b : Fin 11} (hab : ∀ e ∈ p.edges, repairColour e = a ∨ repairColour e = b)
    (s : Finset V) (hs : ∀ v ∈ p.support, v ∈ s) :
    ∀ v ∈ p.support, v ∈ prune a b s := by
  intro v hv
  let q := p.rotate v hv
  have hq : q.IsCycle := hp.rotate hv
  have hq' : ¬ q.Nil := hq.not_nil
  have hperm e : e ∈ q.edges ↔ e ∈ p.edges := (p.rotate_edges v hv).perm.mem_iff
  have e₁ : s(v,q.snd) ∈ p.edges := (hperm _).mp (q.mk_start_snd_mem_edges hq')
  have e₂ : s(v,q.penultimate) ∈ p.edges := by
    rw [Sym2.eq_swap]
    exact (hperm _).mp (q.mk_penultimate_end_mem_edges hq')
  refine Finset.mem_filter.mpr ⟨hs v hv, ?_⟩
  have h₁ : q.snd ∈ s.filter
      (fun w => v ≠ w ∧ (repairColour s(v,w) = a ∨ repairColour s(v,w) = b)) :=
    Finset.mem_filter.mpr ⟨hs _ (p.snd_mem_support_of_mem_edges e₁), (q.adj_snd hq').ne, hab _ e₁⟩
  have h₂ : q.penultimate ∈ s.filter
      (fun w => v ≠ w ∧ (repairColour s(v,w) = a ∨ repairColour s(v,w) = b)) :=
    Finset.mem_filter.mpr ⟨hs _ (p.snd_mem_support_of_mem_edges e₂),
      (q.adj_penultimate hq').ne.symm, hab _ e₂⟩
  exact Finset.one_lt_card.mpr ⟨q.snd, h₁, q.penultimate, h₂, hq.snd_ne_penultimate⟩

/-- An acyclic repair using at most four fresh colors and no changes to other old colors. -/
theorem acyclic_repairColour : acyclicEdgeColouring G repairColour := by
  classical
  refine ⟨fun _ _ _ huv huw h => repairProper _ _ _ huv.ne huw.ne h, ?_⟩
  intro u p hp
  by_contra! hbad
  let used := (p.edges.map repairColour).toFinset
  have hcard : used.card ≤ 2 := by change used.card < 3 at hbad; omega
  obtain ⟨A, hA, _, hAc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ used) hcard (n := 2) (by simp)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hAc
  have hall (e : Edge) (he : e ∈ p.edges) : repairColour e = a ∨ repairColour e = b := by
    have hc : repairColour e ∈ ({a,b} : Finset (Fin 11)) :=
      hA (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he, rfl⟩))
    simpa using hc
  have survive (k : ℕ) : ∀ v ∈ p.support,
      v ∈ (prune a b)^[k] (Finset.univ : Finset V) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact support_survives p hp hall _ ih
  have hu := survive 8 u p.start_mem_support
  rw [prune_eight] at hu
  exact Finset.notMem_empty u hu

theorem repair_uses_only_fresh_on_changes :
    ∀ u v : V, u ≠ v → (repairColour s(u,v)).val < 7 →
      (repairColour s(u,v)).val + 1 = Nat.xor u.val v.val := by
  decide +kernel

#print axioms acyclic_repairColour
#print axioms repair_uses_only_fresh_on_changes

end FourFreshColours
