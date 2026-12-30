import Kriesell.BoundaryCount
import Kriesell.Structure
import Kriesell.Lifting

namespace Kriesell

open KriesellPilot

private theorem setCard_contractTerminals_lt {n : Nat} (A S : Fin n → Bool)
    (hA_S : 2 ≤ setCard (setInter A S)) :
    setCard (contractTerminals A S) < setCard S := by
  have h1 : setCard (contractTerminals A S) =
      (List.finRange (outsideVerts A).length).countP
        (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      b2n (contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩) :=
    countP_finRange_succ_last (contractTerminals A S)
  have h2 : (List.finRange (outsideVerts A).length).countP
      (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      setCard (setInter (setCompl A) S) := by
    have hcongr : (List.finRange (outsideVerts A).length).countP
        (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (List.finRange (outsideVerts A).length).countP
        (fun i => S ((outsideVerts A)[i.val]'i.isLt)) := by
      apply countP_congr
      intro i _
      unfold contractTerminals
      simp only [i.isLt, ↓reduceDIte]
    rw [hcongr, countP_finRange_getElem S (outsideVerts A)]
    unfold outsideVerts setCard
    rw [countP_filter_and]
    apply countP_congr
    intro v _
    simp [setInter, setCompl]
  have hsplit : setCard S = setCard (setInter A S) + setCard (setInter (setCompl A) S) := by
    have hdiff := setCard_add_diff S A
    have hcongr1 : setCard (setInter S A) = setCard (setInter A S) := by
      apply setCard_congr; intro v; simp [setInter, Bool.and_comm]
    have hcongr2 : setCard (setDiff S A) = setCard (setInter (setCompl A) S) := by
      apply setCard_congr; intro v; simp [setDiff, setInter, setCompl, Bool.and_comm]
    omega
  have hb : b2n (contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩) ≤ 1 := by
    unfold b2n; cases contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩ <;> simp
  omega

private theorem no_min_counterexample {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (h : IsMinCounterexample G S) : False := by
  have h3 : 3 ≤ setCard S := minCE_three_le_setCard h
  have hloopless : ∀ e : Fin m, G.isLoop e = false := minCE_loopless h
  have hdeg3 : ∀ w : Fin n, S w = false → cutDeg G w = 3 := minCE_steiner_deg3 h
  have hdist : ∀ w : Fin n, S w = false →
      ∀ e1 e2 : Fin m, ∀ x y : Fin n,
        e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ y :=
    fun w hwS _ _ _ _ hne hl1 hl2 => minCE_steiner_distinct_neighbors h hwS hne hl1 hl2
  by_cases hex : ∃ A : Fin n → Bool, IsNontrivialTight6Cut G S A
  · have ⟨A, hA, hmin⟩ := minCE_exists_minimal_nontrivial hex
    have hA_S : 2 ≤ setCard (setInter A S) := hA.1
    have hB_S : 2 ≤ setCard (setInter (setCompl A) S) := hA.2.1
    have hA_cut : G.cutSize A = 6 := hA.2.2
    have hpack_B : HasSteinerTreePacking (contractShore G A) (contractTerminals A S) 2 :=
      h.ihS _ _ (contractShore G A) (contractTerminals A S)
        (setCard_contractTerminals_lt A S hA_S)
        (contractShore_nonempty A S h.nonempty)
        (contractShore_termEdgeConn G A S 6 h.conn)
    have hpack : HasSteinerTreePacking G S 2 :=
      case_minimal_shore_lifting G S A h.conn hloopless hdeg3 hdist
        hA_S hB_S hA_cut
        (fun X hXS hXB hXc => hmin X ⟨hXS, hXB, hXc⟩)
        (minCE_minimal_shore_steiner_indep h hA hmin)
        (fun w hAw hwS => minCE_minimal_shore_boundary_le_one h hA hAw hwS)
        hpack_B
    exact h.noPack hpack
  · have hindep : ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true :=
      minCE_steiner_indep_of_no_nontrivial h hex
    have hpack : HasSteinerTreePacking G S 2 :=
      case_quasi_bipartite_packing G S h3 h.conn hloopless hdeg3 hdist hindep
    exact h.noPack hpack

private theorem claimA_strong :
    ∀ kS : Nat, ∀ kNM : Nat,
      ∀ (n m : Nat) (G : Multigraph n m) (S : Fin n → Bool),
        setCard S = kS → n + m = kNM →
        NonemptySet S → TermEdgeConnAtLeast G S 6 →
        HasSteinerTreePacking G S 2 := by
  intro kS
  induction kS using Nat.strongRecOn with
  | ind kS ihS =>
    intro kNM
    induction kNM using Nat.strongRecOn with
    | ind kNM ihNM =>
      intro n m G S hS hNM hne hconn
      exact Classical.byContradiction fun hno =>
        no_min_counterexample G S
          { nonempty := hne
            conn := hconn
            noPack := hno
            ihS := fun n' m' G' S' hlt hne' hconn' =>
              ihS (setCard S') (hS ▸ hlt) (n' + m') n' m' G' S' rfl rfl hne' hconn'
            ihNM := fun n' m' G' S' heq hlt hne' hconn' =>
              ihNM (n' + m') (hNM ▸ hlt) n' m' G' S' (heq.trans hS) rfl hne' hconn' }

/-- Claim A (`KriesellPilot.ClaimA_Stmt`, i.e., `KriesellPilot.SteinerPackingStmt 2 6`):
For every finite undirected multigraph `G` with a nonempty terminal set `S`,
if every `S`-separating cut has at least `6` edges, then `G` admits `2` pairwise
edge-disjoint `S`-Steiner trees. -/
theorem claimA : KriesellPilot.ClaimA_Stmt := by
  intro n m G S hne hconn
  exact claimA_strong (setCard S) (n + m) n m G S rfl rfl hne hconn

end Kriesell
