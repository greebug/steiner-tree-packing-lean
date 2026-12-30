/-
  Kriesell/Structure.lean
  Minimal counterexample hypothesis bundle and structural reduction lemmas
  for Kriesell Lean Claim A (Lemmas 1, 2, 3, 5(1-2), and 6 of A_independent.md).

  Pure Lean 4 core (`Init` + `Kriesell.GraphOps` + `Kriesell.Menger` + `Kriesell.SplittingOff` only):
  zero Mathlib imports, zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Kriesell.GraphOps
import Kriesell.Menger
import Kriesell.SplittingOff

namespace Kriesell

open KriesellPilot

/-! ## 1. Minimal Counterexample Hypothesis & Elementary `setCard` Helpers -/

/-- `(G, S)` is a minimal counterexample to Claim A: `S` is nonempty, `λ_G(S) ≥ 6`,
    `G` has no 2 edge-disjoint `S`-Steiner trees, and every graph with strictly smaller
    `|S|`, or equal `|S|` and strictly smaller `n + m`, DOES have a 2-packing. -/
structure IsMinCounterexample {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool) : Prop where
  nonempty : NonemptySet S
  conn : TermEdgeConnAtLeast G S 6
  noPack : ¬ HasSteinerTreePacking G S 2
  ihS : ∀ (n' m' : Nat) (G' : Multigraph n' m') (S' : Fin n' → Bool),
    setCard S' < setCard S → NonemptySet S' → TermEdgeConnAtLeast G' S' 6 →
    HasSteinerTreePacking G' S' 2
  ihNM : ∀ (n' m' : Nat) (G' : Multigraph n' m') (S' : Fin n' → Bool),
    setCard S' = setCard S → n' + m' < n + m → NonemptySet S' → TermEdgeConnAtLeast G' S' 6 →
    HasSteinerTreePacking G' S' 2

private theorem setCard_eq_one_iff {n : Nat} (A : Fin n → Bool) :
    setCard A = 1 ↔ ∃ s : Fin n, ∀ x : Fin n, A x = true ↔ x = s := by
  constructor
  · intro h1
    have ⟨s, hs⟩ := (setCard_pos_iff A).mp (by omega)
    refine ⟨s, fun x => ⟨fun hx => ?_, fun hxs => hxs ▸ hs⟩⟩
    apply Classical.byContradiction
    intro hne
    have h2 : 2 ≤ setCard A :=
      (setCard_ge_two_iff A).mpr ⟨s, x, fun heq => hne heq.symm, hs, hx⟩
    omega
  · intro ⟨s, hs⟩
    have hcongr : ∀ x : Fin n, A x = (x == s) := by
      intro x
      cases hAx : A x
      · cases hxs : (x == s)
        · rfl
        · exfalso
          have h1 := (hs x).mpr (beq_iff_eq.mp hxs)
          rw [hAx] at h1; cases h1
      · have heq := (hs x).mp hAx
        rw [heq, beq_self_eq_true]
    rw [setCard_congr hcongr, setCard_singleton]

private theorem setCard_eq_two_iff {n : Nat} (A : Fin n → Bool) :
    setCard A = 2 ↔
      ∃ s1 s2 : Fin n, s1 ≠ s2 ∧ ∀ x : Fin n, A x = true ↔ x = s1 ∨ x = s2 := by
  constructor
  · intro h2
    have ⟨s1, s2, hne, hs1, hs2⟩ := (setCard_ge_two_iff A).mp (by omega)
    refine ⟨s1, s2, hne, fun x => ⟨fun hx => ?_, fun hor => by
      cases hor with
      | inl h => exact h ▸ hs1
      | inr h => exact h ▸ hs2⟩⟩
    apply Classical.byContradiction
    intro hnot
    have hne1 : x ≠ s1 := fun h => hnot (Or.inl h)
    have hne2 : x ≠ s2 := fun h => hnot (Or.inr h)
    have hrem := countP_remove_two A (noDup_finRange n) (mem_finRange s1) (mem_finRange s2) hne
    rw [hs1, hs2] at hrem
    change (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) + 1 + 1 =
      setCard A at hrem
    have hpos : 0 < (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) :=
      (countP_pos_iff _ _).mpr ⟨x, mem_finRange x, by
        simp [bne_eq_true_of_ne hne1, bne_eq_true_of_ne hne2, hx]⟩
    omega
  · intro ⟨s1, s2, hne, hiff⟩
    have hs1 : A s1 = true := (hiff s1).mpr (Or.inl rfl)
    have hs2 : A s2 = true := (hiff s2).mpr (Or.inr rfl)
    have hrem := countP_remove_two A (noDup_finRange n) (mem_finRange s1) (mem_finRange s2) hne
    rw [hs1, hs2] at hrem
    have hzero : (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) = 0 := by
      apply countP_eq_zero_of_false
      intro z
      cases hAz : A z
      · simp
      · cases (hiff z).mp hAz with
        | inl h1 => subst h1; simp
        | inr h2 => subst h2; simp
    change (List.finRange n).countP (fun z => ((z != s1) && (z != s2)) && A z) + 1 + 1 =
      setCard A at hrem
    omega

private theorem setCard_inducedTerminals {n : Nat} (U S : Fin n → Bool)
    (hsub : ∀ s : Fin n, S s = true → U s = true) :
    setCard (inducedTerminals U S) = setCard S := by
  unfold setCard inducedTerminals
  rw [countP_finRange_getElem S (vertsOf U)]
  unfold vertsOf
  apply countP_filter_of_imp S U
  intro x hUx
  cases hSx : S x
  · rfl
  · rw [hsub x hSx] at hUx; cases hUx

private theorem setCard_deleteVertTerminals {n : Nat} (w : Fin n) (S : Fin n → Bool)
    (hwS : S w = false) :
    setCard (deleteVertTerminals w S) = setCard S := by
  apply setCard_inducedTerminals
  intro s hs
  exact bne_eq_true_of_ne (fun h => by rw [h, hwS] at hs; cases hs)

private theorem setCard_contractTerminals_of_singleton {n : Nat} (A S : Fin n → Bool)
    (h1 : setCard (setInter A S) = 1) :
    setCard (contractTerminals A S) = setCard S := by
  unfold setCard
  rw [countP_finRange_succ_last]
  have h1' : (List.finRange (outsideVerts A).length).countP
      (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      setCard (setDiff S A) := by
    have hcongr : (List.finRange (outsideVerts A).length).countP
        (fun i => contractTerminals A S ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (List.finRange (outsideVerts A).length).countP
        (fun i => S ((outsideVerts A)[i.val]'i.isLt)) := by
      apply countP_congr
      intro i _
      unfold contractTerminals
      simp [i.isLt]
    rw [hcongr, countP_finRange_getElem S (outsideVerts A)]
    unfold outsideVerts
    rw [countP_filter_and]
    unfold setCard setDiff
    apply countP_congr
    intro v _
    cases A v <;> cases S v <;> rfl
  have ⟨s, hs⟩ := (setCard_pos_iff (setInter A S)).mp (by omega)
  have ⟨hAs, hSs⟩ := Bool.and_eq_true_iff.mp hs
  have hvA : contractTerminals A S ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩ = true := by
    change contractTerminals A S (contractVertex A) = true
    exact (contractTerminals_iff A S _).mpr ⟨s, contractProj_of_mem A hAs, hSs⟩
  have hinter_comm : setCard (setInter S A) = setCard (setInter A S) := by
    apply setCard_congr
    intro v
    unfold setInter
    cases S v <;> cases A v <;> rfl
  have hadd := setCard_add_diff S A
  rw [h1', hvA]
  change setCard (setDiff S A) + 1 = setCard S
  omega

private theorem isIncident_of_isLink {n m : Nat} {G : Multigraph n m} {e : Fin m} {x y : Fin n}
    (h : G.isLink e x y) : isIncident G x e = true := by
  unfold isIncident
  cases h with
  | inl h => rw [h.1, beq_self_eq_true]; rfl
  | inr h => rw [h.2, beq_self_eq_true]; simp

private theorem ne_of_isLink_loopless {n m : Nat} {G : Multigraph n m} {e : Fin m} {x y : Fin n}
    (hloop : G.isLoop e = false) (h : G.isLink e x y) : x ≠ y := by
  intro heq
  subst heq
  unfold Multigraph.isLoop at hloop
  cases h with
  | inl h => rw [h.1, h.2, beq_self_eq_true] at hloop; cases hloop
  | inr h => rw [h.1, h.2, beq_self_eq_true] at hloop; cases hloop

/-! ## 2. Base Cases (`|S| = 1`, `|S| = 2`, hence `3 ≤ setCard S`) -/

/-- Base case `|S| = 1`: trivial 1-vertex 0-edge tree gives a 2-packing. -/
theorem packing2_of_setCard_eq_one {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (h1 : setCard S = 1) : HasSteinerTreePacking G S 2 := by
  have ⟨s, hs⟩ := (setCard_eq_one_iff S).mp h1
  exact singleton_packing G S s hs 2

/-- Subgraph spanned by the vertices and edges of a walk in `fullSubgraph G`. -/
private def walkSubgraph {n m : Nat} {G : Multigraph n m} {s1 s2 : Fin n}
    (w : Walk (fullSubgraph G) s1 s2) : Subgraph G where
  verts := fun x => w.vertList.any (fun v => v == x)
  edges := fun e => w.edgeList.any (fun e' => e' == e)
  u_mem := fun e he => by
    have ⟨e', he', heq⟩ := List.any_eq_true.mp he
    have heq' : e' = e := beq_iff_eq.mp heq
    subst heq'
    have ⟨hu, _⟩ := w.endpoints_mem_vertList he' (isLink_self G e')
    exact List.any_eq_true.mpr ⟨G.u e', hu, beq_self_eq_true _⟩
  v_mem := fun e he => by
    have ⟨e', he', heq⟩ := List.any_eq_true.mp he
    have heq' : e' = e := beq_iff_eq.mp heq
    subst heq'
    have ⟨_, hv⟩ := w.endpoints_mem_vertList he' (isLink_self G e')
    exact List.any_eq_true.mpr ⟨G.v e', hv, beq_self_eq_true _⟩

private theorem walk_vertList_reaches_end {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk (fullSubgraph G) x y),
      (∀ z, z ∈ w.vertList → H.verts z = true) →
      (∀ e, e ∈ w.edgeList → H.edges e = true) →
      ∀ z, z ∈ w.vertList → Nonempty (Walk H z y)
  | x, _, .nil _, hV, _, z, hz => by
    cases hz with
    | head => exact ⟨.nil (hV x (List.Mem.head _))⟩
    | tail _ h => cases h
  | x, y, .cons e _ hlink rest, hV, hE, z, hz => by
    cases hz with
    | head =>
      have ⟨wrest⟩ := walk_vertList_reaches_end rest
        (fun v hv => hV v (List.Mem.tail _ hv))
        (fun e' he' => hE e' (List.Mem.tail _ he'))
        _ rest.start_mem_vertList
      exact ⟨.cons e (hE e (List.Mem.head _)) hlink wrest⟩
    | tail _ hz' =>
      exact walk_vertList_reaches_end rest
        (fun v hv => hV v (List.Mem.tail _ hv))
        (fun e' he' => hE e' (List.Mem.tail _ he'))
        z hz'

private theorem walkSubgraph_isConnected {n m : Nat} {G : Multigraph n m} {s1 s2 : Fin n}
    (w : Walk (fullSubgraph G) s1 s2) : (walkSubgraph w).IsConnected := by
  refine ⟨⟨s2, List.any_eq_true.mpr ⟨s2, w.end_mem_vertList, beq_self_eq_true _⟩⟩, ?_⟩
  intro x y hx hy
  have ⟨vx, hvx, hxeq⟩ := List.any_eq_true.mp hx
  have ⟨vy, hvy, hyeq⟩ := List.any_eq_true.mp hy
  have hx' : x ∈ w.vertList := beq_iff_eq.mp hxeq ▸ hvx
  have hy' : y ∈ w.vertList := beq_iff_eq.mp hyeq ▸ hvy
  have hV : ∀ z, z ∈ w.vertList → (walkSubgraph w).verts z = true :=
    fun z hz => List.any_eq_true.mpr ⟨z, hz, beq_self_eq_true _⟩
  have hE : ∀ e, e ∈ w.edgeList → (walkSubgraph w).edges e = true :=
    fun e he => List.any_eq_true.mpr ⟨e, he, beq_self_eq_true _⟩
  have ⟨wx⟩ := walk_vertList_reaches_end w hV hE x hx'
  have ⟨wy⟩ := walk_vertList_reaches_end w hV hE y hy'
  exact ⟨wx.append wy.reverse⟩

/-- Base case `|S| = 2`: Menger's theorem at `L = 6` yields 2 edge-disjoint `S`-Steiner trees. -/
theorem packing2_of_setCard_eq_two {n m : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (h2 : setCard S = 2) (hconn : TermEdgeConnAtLeast G S 6) :
    HasSteinerTreePacking G S 2 := by
  have ⟨s1, s2, hne, hiff⟩ := (setCard_eq_two_iff S).mp h2
  have hs1 : S s1 = true := (hiff s1).mpr (Or.inl rfl)
  have hs2 : S s2 = true := (hiff s2).mpr (Or.inr rfl)
  have hcut : ∀ X : Fin n → Bool, X s1 = true → X s2 = false → 6 ≤ G.cutSize X := by
    intro X hX1 hX2
    exact hconn X ⟨⟨s1, hs1, hX1⟩, ⟨s2, hs2, hX2⟩⟩
  have ⟨P, _, _, hdisj⟩ := menger_edge_disjoint_walks G s1 s2 hne 6 hcut
  let w0 := P ⟨0, by omega⟩
  let w1 := P ⟨1, by omega⟩
  apply packing2_of_edgeDisjoint_connected (walkSubgraph w0) (walkSubgraph w1)
    (walkSubgraph_isConnected w0) (walkSubgraph_isConnected w1)
  · intro s hs
    cases (hiff s).mp hs with
    | inl h =>
      subst s
      exact List.any_eq_true.mpr ⟨s1, w0.start_mem_vertList, beq_self_eq_true _⟩
    | inr h =>
      subst s
      exact List.any_eq_true.mpr ⟨s2, w0.end_mem_vertList, beq_self_eq_true _⟩
  · intro s hs
    cases (hiff s).mp hs with
    | inl h =>
      subst s
      exact List.any_eq_true.mpr ⟨s1, w1.start_mem_vertList, beq_self_eq_true _⟩
    | inr h =>
      subst s
      exact List.any_eq_true.mpr ⟨s2, w1.end_mem_vertList, beq_self_eq_true _⟩
  · intro e he0
    cases he1 : (walkSubgraph w1).edges e
    · rfl
    · exfalso
      have ⟨e0', hmem0, heq0⟩ := List.any_eq_true.mp he0
      have ⟨e1', hmem1, heq1⟩ := List.any_eq_true.mp he1
      have h0 : e ∈ w0.edgeList := beq_iff_eq.mp heq0 ▸ hmem0
      have h1 : e ∈ w1.edgeList := beq_iff_eq.mp heq1 ▸ hmem1
      have hne01 : (⟨0, by omega⟩ : Fin 6) ≠ ⟨1, by omega⟩ := by
        intro heq
        have := congrArg Fin.val heq
        simp at this
      exact hdisj ⟨0, by omega⟩ ⟨1, by omega⟩ hne01 e h0 h1

/-- Lemma 1 of `A_independent.md`: any minimal counterexample has `|S| ≥ 3`. -/
theorem minCE_three_le_setCard {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) : 3 ≤ setCard S := by
  have hpos : 0 < setCard S := (setCard_pos_iff S).mpr h.nonempty
  by_cases h1 : setCard S = 1
  · exact absurd (packing2_of_setCard_eq_one G S h1) h.noPack
  · by_cases h2 : setCard S = 2
    · exact absurd (packing2_of_setCard_eq_two G S h2 h.conn) h.noPack
    · omega

/-! ## 3. Basic Structure of a Minimal Counterexample (Lemma 2) -/

/-- A minimal counterexample is loopless. -/
theorem minCE_loopless {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) : ∀ e : Fin m, G.isLoop e = false := by
  intro e
  cases hl : G.isLoop e
  · rfl
  · exfalso
    have hlt := deleteLoops_edges_lt G ⟨e, hl⟩
    have hconn' : TermEdgeConnAtLeast (deleteLoops G) S 6 :=
      (loop_cut_invariant G S 6).mpr h.conn
    have hpack' : HasSteinerTreePacking (deleteLoops G) S 2 :=
      h.ihNM n (nonLoopIds G).length (deleteLoops G) S rfl (by omega) h.nonempty hconn'
    exact h.noPack (deleteLoops_packing_lift G S hpack')

/-- A minimal counterexample is edge-critical for `λ_G(S) ≥ 6`. -/
theorem minCE_edgeCritical {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) : EdgeCritical G S 6 := by
  intro e
  apply Classical.byContradiction
  intro hno
  have hconn' : TermEdgeConnAtLeast (deleteEdge G e) S 6 := by
    intro X hX
    have hge := h.conn X hX
    have hadd := deleteEdge_cutSize_add G e X
    cases hc : G.crosses X e
    · rw [hc] at hadd
      unfold b2n at hadd
      simp at hadd
      omega
    · by_cases h6 : G.cutSize X = 6
      · exact absurd ⟨X, hX, hc, h6⟩ hno
      · rw [hc] at hadd
        unfold b2n at hadd
        simp at hadd
        omega
  have hlt := deleteEdge_edges_lt e
  have hpack' : HasSteinerTreePacking (deleteEdge G e) S 2 :=
    h.ihNM n (remainingEdges e).length (deleteEdge G e) S rfl (by omega) h.nonempty hconn'
  exact h.noPack (deleteEdge_packing_lift G e S hpack')

/-- A minimal counterexample has no bridge cut separating any vertex `w`. -/
theorem minCE_noBridge {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) (w : Fin n) : NoBridgeAt G w :=
  noBridgeAt_of_edgeCritical G S 6 w (by omega) h.conn (minCE_edgeCritical h)

/-- Helper: reduce by deleting a Steiner vertex `w` all of whose incident edges go to a single `x ≠ w`. -/
private theorem minCE_absurd_single_neighbor {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) {w x : Fin n}
    (hwS : S w = false) (hxw : x ≠ w)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false → G.isLink e w x) :
    False := by
  have hconn' := deleteVert_termEdgeConn_of_single_neighbor G S 6 hwS hxw hnb h.conn
  have hpack' := h.ihNM _ _ (deleteVert G w) (deleteVertTerminals w S)
    (setCard_deleteVertTerminals w S hwS)
    (deleteVert_size_lt G w).2
    (deleteVert_nonempty h.nonempty hwS)
    hconn'
  exact h.noPack (deleteVert_packing_lift G w S hwS hpack')

/-- Helper: reduce by deleting `w` and adding edge `xy` when all incident edges at `w` either
    link `w` to `x` or equal `e_y` (linking `w` to `y`), with at least 2 distinct incident edges. -/
private theorem minCE_absurd_deleteVertAddEdge {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) {w x y : Fin n} {e1 e2 : Fin m}
    (hwS : S w = false) (hxw : x ≠ w) (hyw : y ≠ w)
    (hne : e1 ≠ e2) (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false →
      G.isLink e w x ∨ e = e2) :
    False := by
  have hconn' := deleteVertAddEdge_termEdgeConn G S 6 hwS hxw hyw hl2 hnb h.conn
  have ⟨hvlt, helt⟩ := deleteVertAddEdge_size_lt G w hne
    (isIncident_of_isLink hl1) (isIncident_of_isLink hl2)
  have hpack' := h.ihNM _ _ (deleteVertAddEdge G w x y hxw hyw) (deleteVertTerminals w S)
    (setCard_deleteVertTerminals w S hwS)
    (by omega)
    (deleteVert_nonempty h.nonempty hwS)
    hconn'
  exact h.noPack (deleteVertAddEdge_packing_lift G hxw hyw hl1 hl2 S hwS hpack')

/-- Every Steiner vertex `w ∉ S` in a minimal counterexample has degree exactly 3. -/
theorem minCE_steiner_deg3 {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) (w : Fin n) (hwS : S w = false) :
    cutDeg G w = 3 := by
  have hloop := minCE_loopless h
  have hdeg_eq : cutDeg G w = incDeg G w := cutDeg_eq_incDeg_of_loopless hloop w
  have hlen : (incidentEdges G w).length = incDeg G w := incidentEdges_length G w
  by_cases h0 : cutDeg G w = 0
  · exfalso
    have ⟨s, hs⟩ := h.nonempty
    have hsw : s ≠ w := fun heq => by rw [heq, hwS] at hs; cases hs
    apply minCE_absurd_single_neighbor h hwS hsw
    intro e hinc _
    have hmem : e ∈ incidentEdges G w := (mem_incidentEdges_iff G w e).mpr hinc
    cases hlist : incidentEdges G w with
    | nil => rw [hlist] at hmem; cases hmem
    | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
  · by_cases h1 : cutDeg G w = 1
    · exfalso
      cases hlist : incidentEdges G w with
      | nil => rw [hlist] at hlen; simp at hlen; omega
      | cons e1 tl =>
        cases tl with
        | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
        | nil =>
          have hinc1 : isIncident G w e1 = true :=
            (mem_incidentEdges_iff G w e1).mp (by rw [hlist]; exact List.Mem.head _)
          let x := otherEndpoint G w e1
          have hl1 : G.isLink e1 w x := isLink_otherEndpoint hinc1
          have hxw : x ≠ w := otherEndpoint_ne_of_loopless (hloop e1) hinc1
          apply minCE_absurd_single_neighbor h hwS hxw
          intro e hinc _
          have hmem : e ∈ [e1] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
          cases hmem with
          | head => exact hl1
          | tail _ hm => cases hm
    · by_cases h2 : cutDeg G w = 2
      · exfalso
        cases hlist : incidentEdges G w with
        | nil => rw [hlist] at hlen; simp at hlen; omega
        | cons e1 tl =>
          cases tl with
          | nil => rw [hlist] at hlen; simp at hlen; omega
          | cons e2 tl2 =>
            cases tl2 with
            | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
            | nil =>
              have hnd : NoDup [e1, e2] := hlist ▸ noDup_incidentEdges G w
              have hne : e1 ≠ e2 := by
                cases hnd with
                | cons hnot _ => exact fun heq => by subst heq; exact hnot (List.Mem.head _)
              have hinc1 : isIncident G w e1 = true :=
                (mem_incidentEdges_iff G w e1).mp (by rw [hlist]; exact List.Mem.head _)
              have hinc2 : isIncident G w e2 = true :=
                (mem_incidentEdges_iff G w e2).mp (by rw [hlist]; exact List.Mem.tail _ (List.Mem.head _))
              let x := otherEndpoint G w e1
              let y := otherEndpoint G w e2
              have hl1 : G.isLink e1 w x := isLink_otherEndpoint hinc1
              have hl2 : G.isLink e2 w y := isLink_otherEndpoint hinc2
              have hxw : x ≠ w := otherEndpoint_ne_of_loopless (hloop e1) hinc1
              have hyw : y ≠ w := otherEndpoint_ne_of_loopless (hloop e2) hinc2
              have hall : ∀ e : Fin m, isIncident G w e = true → e = e1 ∨ e = e2 := by
                intro e hinc
                have hmem : e ∈ [e1, e2] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
                cases hmem with
                | head => exact Or.inl rfl
                | tail _ hm =>
                  cases hm with
                  | head => exact Or.inr rfl
                  | tail _ hm2 => cases hm2
              by_cases hxy : x = y
              · apply minCE_absurd_single_neighbor h hwS hxw
                intro e hinc _
                cases hall e hinc with
                | inl he => rw [he]; exact hl1
                | inr he => rw [he, hxy]; exact hl2
              · apply minCE_absurd_deleteVertAddEdge h hwS hxw hyw hne hl1 hl2
                intro e hinc _
                cases hall e hinc with
                | inl he => rw [he]; exact Or.inl hl1
                | inr he => exact Or.inr he
      · by_cases h4 : 4 ≤ cutDeg G w
        · exfalso
          cases terminal_splitting_off_six_graphOps G S w hloop hwS h.conn
              (minCE_edgeCritical h) h4 with
          | inl hsame =>
            have ⟨e1, e2, x, hne, _, _, hconn'⟩ := hsame
            have hlt := splitOffSame_edges_lt hne
            have hpack' := h.ihNM n (keptEdges e1 e2).length (splitOffSame G e1 e2) S
              rfl (by omega) h.nonempty hconn'
            exact h.noPack (splitOffSame_packing_lift G e1 e2 S hpack')
          | inr hdiff =>
            have ⟨e1, e2, x, y, hne, _, hl1, hl2, hconn'⟩ := hdiff
            have hlt := splitOffDiff_edges_lt hne
            have hpack' := h.ihNM n ((keptEdges e1 e2).length + 1)
              (splitOffDiff G e1 e2 x y) S rfl (by omega) h.nonempty hconn'
            exact h.noPack (splitOffDiff_packing2_lift G hl1 hl2 S hpack')
        · omega

/-- Distinct edges incident to a Steiner vertex `w` have distinct other endpoints. -/
theorem minCE_steiner_distinct_neighbors {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) {w x y : Fin n} {e1 e2 : Fin m}
    (hwS : S w = false) (hne : e1 ≠ e2)
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y) :
    x ≠ y := by
  intro hxy
  subst hxy
  have hloop := minCE_loopless h
  have hdeg3 := minCE_steiner_deg3 h w hwS
  have hdeg_eq := cutDeg_eq_incDeg_of_loopless hloop w
  have hlen : (incidentEdges G w).length = incDeg G w := incidentEdges_length G w
  cases hlist : incidentEdges G w with
  | nil => rw [hlist] at hlen; simp at hlen; omega
  | cons a tl1 =>
    cases tl1 with
    | nil => rw [hlist] at hlen; simp at hlen; omega
    | cons b tl2 =>
      cases tl2 with
      | nil => rw [hlist] at hlen; simp at hlen; omega
      | cons c tl3 =>
        cases tl3 with
        | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
        | nil =>
          have hall3 : ∀ e : Fin m, isIncident G w e = true → e = a ∨ e = b ∨ e = c := by
            intro e hinc
            have hmem : e ∈ [a, b, c] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
            cases hmem with
            | head => exact Or.inl rfl
            | tail _ h1 =>
              cases h1 with
              | head => exact Or.inr (Or.inl rfl)
              | tail _ h2 =>
                cases h2 with
                | head => exact Or.inr (Or.inr rfl)
                | tail _ h3 => cases h3
          have hinc_a : isIncident G w a = true :=
            (mem_incidentEdges_iff G w a).mp (by rw [hlist]; exact List.Mem.head _)
          have hinc_b : isIncident G w b = true :=
            (mem_incidentEdges_iff G w b).mp (by rw [hlist]; exact List.Mem.tail _ (List.Mem.head _))
          have hinc_c : isIncident G w c = true :=
            (mem_incidentEdges_iff G w c).mp
              (by rw [hlist]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          have h1_in := hall3 e1 (isIncident_of_isLink hl1)
          have h2_in := hall3 e2 (isIncident_of_isLink hl2)
          -- Extract the 3rd incident edge `e3` covering `incidentEdges G w = {e1, e2, e3}`.
          have ⟨e3, hinc3, hall_e⟩ :
              ∃ e3 : Fin m, isIncident G w e3 = true ∧
                ∀ e : Fin m, isIncident G w e = true → e = e1 ∨ e = e2 ∨ e = e3 := by
            rcases h1_in with rfl | rfl | rfl <;> rcases h2_in with h2eq | h2eq | h2eq
            · exact absurd h2eq.symm hne
            · subst h2eq
              exact ⟨c, hinc_c, fun e he => hall3 e he⟩
            · subst h2eq
              exact ⟨b, hinc_b, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)⟩
            · subst h2eq
              exact ⟨c, hinc_c, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr rfl)⟩
            · exact absurd h2eq.symm hne
            · subst h2eq
              exact ⟨a, hinc_a, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)⟩
            · subst h2eq
              exact ⟨b, hinc_b, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl rfl⟩
            · subst h2eq
              exact ⟨a, hinc_a, fun e he => by
                rcases hall3 e he with rfl | rfl | rfl
                · exact Or.inr (Or.inr rfl)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl⟩
            · exact absurd h2eq.symm hne
          let z := otherEndpoint G w e3
          have hl3 : G.isLink e3 w z := isLink_otherEndpoint hinc3
          have hzw : z ≠ w := otherEndpoint_ne_of_loopless (hloop e3) hinc3
          have hxw : x ≠ w := (ne_of_isLink_loopless (hloop e1) hl1).symm
          by_cases hzx : z = x
          · apply minCE_absurd_single_neighbor h hwS hxw
            intro e hinc _
            rcases hall_e e hinc with rfl | rfl | rfl
            · exact hl1
            · exact hl2
            · exact hzx ▸ hl3
          · have hne13 : e1 ≠ e3 := by
              intro heq
              subst heq
              cases isLink_eq_pairs hl1 hl3 with
              | inl heqs => exact hzx heqs.2.symm
              | inr heqs => exact hxw heqs.2
            apply minCE_absurd_deleteVertAddEdge h hwS hxw hzw hne13 hl1 hl3
            intro e hinc _
            rcases hall_e e hinc with rfl | rfl | rfl
            · exact Or.inl hl1
            · exact Or.inl hl2
            · exact Or.inr rfl

/-- Packaging lemma: every Steiner vertex `w ∉ S` is incident to exactly 3 distinct edges
    joining `w` to 3 pairwise distinct neighbors (all `≠ w`). -/
theorem minCE_steiner_three_edges {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) {w : Fin n} (hwS : S w = false) :
    ∃ (e1 e2 e3 : Fin m) (x1 x2 x3 : Fin n),
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      x1 ≠ w ∧ x2 ≠ w ∧ x3 ≠ w ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink e3 w x3 ∧
      (∀ e : Fin m, isIncident G w e = true → e = e1 ∨ e = e2 ∨ e = e3) := by
  have hloop := minCE_loopless h
  have hdeg3 := minCE_steiner_deg3 h w hwS
  have hdeg_eq := cutDeg_eq_incDeg_of_loopless hloop w
  have hlen : (incidentEdges G w).length = incDeg G w := incidentEdges_length G w
  cases hlist : incidentEdges G w with
  | nil => rw [hlist] at hlen; simp at hlen; omega
  | cons e1 tl1 =>
    cases tl1 with
    | nil => rw [hlist] at hlen; simp at hlen; omega
    | cons e2 tl2 =>
      cases tl2 with
      | nil => rw [hlist] at hlen; simp at hlen; omega
      | cons e3 tl3 =>
        cases tl3 with
        | cons _ _ => rw [hlist] at hlen; simp at hlen; omega
        | nil =>
          have hnd : NoDup [e1, e2, e3] := hlist ▸ noDup_incidentEdges G w
          cases hnd with
          | cons hnot1 hnd23 =>
            cases hnd23 with
            | cons hnot2 _ =>
              have hne12 : e1 ≠ e2 := fun heq => by subst heq; exact hnot1 (List.Mem.head _)
              have hne13 : e1 ≠ e3 := fun heq => by
                subst heq; exact hnot1 (List.Mem.tail _ (List.Mem.head _))
              have hne23 : e2 ≠ e3 := fun heq => by subst heq; exact hnot2 (List.Mem.head _)
              have hinc1 : isIncident G w e1 = true :=
                (mem_incidentEdges_iff G w e1).mp (by rw [hlist]; exact List.Mem.head _)
              have hinc2 : isIncident G w e2 = true :=
                (mem_incidentEdges_iff G w e2).mp (by rw [hlist]; exact List.Mem.tail _ (List.Mem.head _))
              have hinc3 : isIncident G w e3 = true :=
                (mem_incidentEdges_iff G w e3).mp
                  (by rw [hlist]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
              let x1 := otherEndpoint G w e1
              let x2 := otherEndpoint G w e2
              let x3 := otherEndpoint G w e3
              have hl1 : G.isLink e1 w x1 := isLink_otherEndpoint hinc1
              have hl2 : G.isLink e2 w x2 := isLink_otherEndpoint hinc2
              have hl3 : G.isLink e3 w x3 := isLink_otherEndpoint hinc3
              refine ⟨e1, e2, e3, x1, x2, x3,
                hne12, hne13, hne23,
                minCE_steiner_distinct_neighbors h hwS hne12 hl1 hl2,
                minCE_steiner_distinct_neighbors h hwS hne13 hl1 hl3,
                minCE_steiner_distinct_neighbors h hwS hne23 hl2 hl3,
                otherEndpoint_ne_of_loopless (hloop e1) hinc1,
                otherEndpoint_ne_of_loopless (hloop e2) hinc2,
                otherEndpoint_ne_of_loopless (hloop e3) hinc3,
                hl1, hl2, hl3, ?_⟩
              intro e hinc
              have hmem : e ∈ [e1, e2, e3] := hlist ▸ (mem_incidentEdges_iff G w e).mpr hinc
              cases hmem with
              | head => exact Or.inl rfl
              | tail _ h1 =>
                cases h1 with
                | head => exact Or.inr (Or.inl rfl)
                | tail _ h2 =>
                  cases h2 with
                  | head => exact Or.inr (Or.inr rfl)
                  | tail _ h3 => cases h3

/-! ## 4. Singleton-Shore Contraction Lemma (Lemma 3 of `A_independent.md`) -/

/-- Inverse of `contractProj A` on vertices strictly outside `A` (with fallback at `contractVertex A`). -/
private def unprojOutside {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    (x' : Fin ((outsideVerts A).length + 1)) : Fin n :=
  if hx : x'.val < (outsideVerts A).length then (outsideVerts A)[x'.val]'hx else fallback

private theorem unprojOutside_val_lt {n : Nat} (A : Fin n → Bool)
    {x' : Fin ((outsideVerts A).length + 1)} (hne : x' ≠ contractVertex A) :
    x'.val < (outsideVerts A).length := by
  have hlt := x'.isLt
  by_cases h : x'.val < (outsideVerts A).length
  · exact h
  · exfalso
    apply hne
    apply Fin.ext
    simp only [contractVertex]
    omega

private theorem unprojOutside_not_mem {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    {x' : Fin ((outsideVerts A).length + 1)} (hne : x' ≠ contractVertex A) :
    A (unprojOutside A fallback x') = false := by
  have hlt := unprojOutside_val_lt A hne
  simp only [unprojOutside, hlt, ↓reduceDIte]
  exact (mem_outsideVerts_iff A _).mp (getElem_mem_list (outsideVerts A) x'.val hlt)

private theorem contractProj_unprojOutside {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    {x' : Fin ((outsideVerts A).length + 1)} (hne : x' ≠ contractVertex A) :
    contractProj A (unprojOutside A fallback x') = x' := by
  have hlt := unprojOutside_val_lt A hne
  simp only [unprojOutside, hlt, ↓reduceDIte]
  rw [contractProj_outside_getElem A ⟨x'.val, hlt⟩]

private theorem unprojOutside_contractProj {n : Nat} (A : Fin n → Bool) (fallback : Fin n)
    {v : Fin n} (hv : A v = false) :
    unprojOutside A fallback (contractProj A v) = v := by
  have hne := contractProj_ne_of_not_mem A hv
  exact contractProj_inj_outside A (unprojOutside_not_mem A fallback hne) hv
    (contractProj_unprojOutside A fallback hne)

private theorem isLink_unprojOutside {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    (fallback : Fin n) {idx : Fin (contractEdges G A).length}
    {x' y' : Fin ((outsideVerts A).length + 1)}
    (hx' : x' ≠ contractVertex A) (hy' : y' ≠ contractVertex A)
    (hlink : (contractShore G A).isLink idx x' y') :
    G.isLink (contractEdgeMap G A idx)
      (unprojOutside A fallback x') (unprojOutside A fallback y') := by
  have hAx := unprojOutside_not_mem A fallback hx'
  have hAy := unprojOutside_not_mem A fallback hy'
  have hpx := contractProj_unprojOutside A fallback hx'
  have hpy := contractProj_unprojOutside A fallback hy'
  unfold Multigraph.isLink contractShore at hlink
  unfold contractEdgeMap
  cases hlink with
  | inl h =>
    have hu_f : A (G.u ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAu : A (G.u ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAu).symm.trans h.1).symm hx'
    have hv_f : A (G.v ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAv : A (G.v ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAv).symm.trans h.2).symm hy'
    exact Or.inl ⟨contractProj_inj_outside A hu_f hAx (h.1.trans hpx.symm),
                  contractProj_inj_outside A hv_f hAy (h.2.trans hpy.symm)⟩
  | inr h =>
    have hu_f : A (G.u ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAu : A (G.u ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAu).symm.trans h.1).symm hy'
    have hv_f : A (G.v ((contractEdges G A)[idx.val]'idx.isLt)) = false := by
      cases hAv : A (G.v ((contractEdges G A)[idx.val]'idx.isLt))
      · rfl
      · exact absurd ((contractProj_of_mem A hAv).symm.trans h.2).symm hx'
    exact Or.inr ⟨contractProj_inj_outside A hu_f hAy (h.1.trans hpy.symm),
                  contractProj_inj_outside A hv_f hAx (h.2.trans hpx.symm)⟩

/-- Lift any walk in `contractShore G A` that avoids `contractVertex A` into a subgraph `H` of `G`. -/
private def liftWalkOutside {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    {T' : Subgraph (contractShore G A)} {H : Subgraph G} (fallback : Fin n) :
    ∀ {x' y' : Fin ((outsideVerts A).length + 1)} (w : Walk T' x' y'),
      (∀ idx, idx ∈ w.edgeList → H.edges (contractEdgeMap G A idx) = true) →
      (∀ z', z' ∈ w.vertList → z' ≠ contractVertex A) →
      H.verts (unprojOutside A fallback x') = true →
      Walk H (unprojOutside A fallback x') (unprojOutside A fallback y')
  | _, _, .nil _, _, _, hx => .nil hx
  | _, _, @Walk.cons _ _ _ _ x' y' _ idx _ hlink rest, hE, hV, _ =>
    have hx' : x' ≠ contractVertex A := hV x' (List.Mem.head _)
    have hy' : y' ≠ contractVertex A := hV y' (List.Mem.tail _ rest.start_mem_vertList)
    have hle := isLink_unprojOutside A fallback hx' hy' hlink
    have heH : H.edges (contractEdgeMap G A idx) = true := hE idx (List.Mem.head _)
    have hyH : H.verts (unprojOutside A fallback y') = true := by
      cases hle with
      | inl h => exact h.2 ▸ H.v_mem _ heH
      | inr h => exact h.1 ▸ H.u_mem _ heH
    .cons (contractEdgeMap G A idx) heH hle
      (liftWalkOutside A fallback rest
        (fun i hi => hE i (List.Mem.tail _ hi))
        (fun z hz => hV z (List.Mem.tail _ hz))
        hyH)

private theorem liftWalkOutside_edgeList {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    {T' : Subgraph (contractShore G A)} {H : Subgraph G} (fallback : Fin n) :
    ∀ {x' y' : Fin ((outsideVerts A).length + 1)} (w : Walk T' x' y')
      (hE : ∀ idx, idx ∈ w.edgeList → H.edges (contractEdgeMap G A idx) = true)
      (hV : ∀ z', z' ∈ w.vertList → z' ≠ contractVertex A)
      (hx : H.verts (unprojOutside A fallback x') = true),
      (liftWalkOutside A fallback w hE hV hx).edgeList = w.edgeList.map (contractEdgeMap G A)
  | _, _, .nil _, _, _, _ => rfl
  | _, _, .cons _ _ _ rest, hE, hV, hx => by
    simp only [liftWalkOutside, Walk.edgeList, List.map_cons]
    exact congrArg (_ :: ·) (liftWalkOutside_edgeList A fallback rest _ _ _)

private theorem walk_verts_mem_of_mem_vertList {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk H x y) (z : Fin n), z ∈ w.vertList → H.verts z = true
  | _, _, .nil hx, z, hz => by
    cases hz with
    | head => exact hx
    | tail _ h => cases h
  | _, _, .cons e he hlink rest, z, hz => by
    cases hz with
    | head => exact Walk.start_mem (.cons e he hlink rest)
    | tail _ hz' => exact walk_verts_mem_of_mem_vertList rest z hz'

private theorem walk_vertList_reaches_start {n m : Nat} {G : Multigraph n m} {H : Subgraph G} :
    ∀ {x y : Fin n} (w : Walk H x y) (z : Fin n), z ∈ w.vertList → Nonempty (Walk H z x)
  | x, _, .nil hx, z, hz => by
    cases hz with
    | head => exact ⟨.nil hx⟩
    | tail _ h => cases h
  | x, _, .cons e he hlink rest, z, hz => by
    cases hz with
    | head => exact ⟨.nil (Walk.start_mem (.cons e he hlink rest))⟩
    | tail _ hz' =>
      have ⟨wz⟩ := walk_vertList_reaches_start rest z hz'
      exact ⟨wz.append (.cons e he (isLink_symm hlink)
        (.nil (Walk.start_mem (.cons e he hlink rest))))⟩

/-- Lemma 3 of `A_independent.md` (Singleton-Shore Contraction Lemma):
    no shore `A` with `|A ∩ S| = 1`, `|A| ≥ 2`, and `|δ_G(A)| = 6` exists in a minimal counterexample. -/
theorem minCE_no_singleton_shore {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S) (A : Fin n → Bool)
    (h1 : setCard (setInter A S) = 1)
    (hA2 : 2 ≤ setCard A)
    (hcut : G.cutSize A = 6) : False := by
  have hloop := minCE_loopless h
  have hS3 := minCE_three_le_setCard h
  have ⟨s, hs_iff⟩ := (setCard_eq_one_iff (setInter A S)).mp h1
  have hs_both : setInter A S s = true := (hs_iff s).mpr rfl
  have ⟨hAs, hSs⟩ := Bool.and_eq_true_iff.mp hs_both
  -- Step 1: Contract `A` to get 2 edge-disjoint Steiner trees `T' 0, T' 1` on `GA = G / A`.
  let GA := contractShore G A
  let SA := contractTerminals A S
  let vA := contractVertex A
  have ⟨hvA_lt, heA_le⟩ := contractShore_size_lt G A hA2
  have hpackA : HasSteinerTreePacking GA SA 2 :=
    h.ihNM _ _ GA SA
      (setCard_contractTerminals_of_singleton A S h1)
      (by omega)
      (contractShore_nonempty A S h.nonempty)
      (contractShore_termEdgeConn G A S 6 h.conn)
  have ⟨T', hT'_trees, hT'_disj⟩ := hpackA
  have hvA_SA : SA vA = true :=
    (contractTerminals_iff A S vA).mpr ⟨s, contractProj_of_mem A hAs, hSs⟩
  -- Step 2: Contract `B = Aᶜ` and apply `menger_boundary_paths` on `GB = G / B`.
  let B := setCompl A
  let GB := contractShore G B
  let vB := contractVertex B
  let sB := contractProj B s
  have hBs : B s = false := by simp [B, setCompl, hAs]
  have hsB_ne : sB ≠ vB := contractProj_ne_of_not_mem B hBs
  have hcutB_deg : GB.cutSize (fun x => x == vB) = 6 := by
    change cutDeg (contractShore G B) (contractVertex B) = 6
    rw [contractShore_cutDeg_vertex G B, cutSize_compl G A, hcut]
  -- There exists a terminal `t` outside `A` (since `|S| ≥ 3` and `|A ∩ S| = 1`).
  have ⟨t, hSt, hAt⟩ : ∃ t : Fin n, S t = true ∧ A t = false := by
    apply Classical.byContradiction
    intro hno
    have hle : setCard S ≤ setCard (setInter A S) := by
      apply setCard_le
      intro x hSx
      cases hAx : A x
      · exact absurd ⟨x, hSx, hAx⟩ hno
      · simp [setInter, hAx, hSx]
    omega
  have hcutB : ∀ Y : Fin ((outsideVerts B).length + 1) → Bool,
      Y sB = true → Y vB = false → 6 ≤ GB.cutSize Y := by
    intro Y hYs hYv
    rw [contractShore_cutSize G B Y]
    apply h.conn
    refine ⟨⟨s, hSs, hYs⟩, ⟨t, hSt, ?_⟩⟩
    have hBt : B t = true := by simp [B, setCompl, hAt]
    dsimp only
    rw [contractProj_of_mem B hBt]
    exact hYv
  have ⟨Q, hQ_disj⟩ := menger_boundary_paths GB sB vB hsB_ne 6 hcutB hcutB_deg
  -- Totalized list of `Fin m` edges of `Q j` for each edge `j` of `GB`.
  let qEdges : Fin (contractEdges G B).length → List (Fin m) := fun j =>
    if hj : GB.crosses (fun x => x == vB) j = true then
      (Q j hj).edgeList.map (contractEdgeMap G B)
    else []
  -- Every edge in `qEdges j` has both endpoints in `A`.
  have hqEdges_in_A : ∀ (j : Fin (contractEdges G B).length) (e : Fin m),
      e ∈ qEdges j → A (G.u e) = true ∧ A (G.v e) = true := by
    intro j e he
    dsimp only [qEdges] at he
    split at he
    · next hj =>
      have ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp he
      subst hk_eq
      have hk_av : (avoidVertSubgraph GB vB).edges k = true := by
        -- Every edge in `w.edgeList` is an edge of the underlying subgraph.
        suffices ∀ {x y : Fin ((outsideVerts B).length + 1)}
            (w : Walk (avoidVertSubgraph GB vB) x y) (k' : Fin (contractEdges G B).length),
            k' ∈ w.edgeList → (avoidVertSubgraph GB vB).edges k' = true by
          exact this (Q j hj) k hk_mem
        intro x y w
        induction w with
        | nil _ => intro _ hm; cases hm
        | cons e' he' _ _ ih =>
          intro k' hm
          cases hm with
          | head => exact he'
          | tail _ hm' => exact ih k' hm'
      have ⟨hu_ne, hv_ne⟩ := Bool.and_eq_true_iff.mp hk_av
      have hu_neq : GB.u k ≠ vB := fun heq => by simp [heq] at hu_ne
      have hv_neq : GB.v k ≠ vB := fun heq => by simp [heq] at hv_ne
      have hBu : B (G.u (contractEdgeMap G B k)) = false := by
        cases hB : B (G.u (contractEdgeMap G B k))
        · rfl
        · exact absurd (contractProj_of_mem B hB) hu_neq
      have hBv : B (G.v (contractEdgeMap G B k)) = false := by
        cases hB : B (G.v (contractEdgeMap G B k))
        · rfl
        · exact absurd (contractProj_of_mem B hB) hv_neq
      change (!A (G.u (contractEdgeMap G B k))) = false at hBu
      change (!A (G.v (contractEdgeMap G B k))) = false at hBv
      constructor
      · cases hAu : A (G.u (contractEdgeMap G B k)) <;> simp_all
      · cases hAv : A (G.v (contractEdgeMap G B k)) <;> simp_all
    · cases he
  -- Distinct `j1 ≠ j2` have disjoint `qEdges`.
  have hqEdges_disj : ∀ (j1 j2 : Fin (contractEdges G B).length),
      j1 ≠ j2 → ∀ e : Fin m, e ∈ qEdges j1 → e ∉ qEdges j2 := by
    intro j1 j2 hne e he1 he2
    dsimp only [qEdges] at he1 he2
    split at he1
    · next hj1 =>
      split at he2
      · next hj2 =>
        have ⟨k1, hk1, heq1⟩ := List.mem_map.mp he1
        have ⟨k2, hk2, heq2⟩ := List.mem_map.mp he2
        have hkeq : k1 = k2 := contractEdgeMap_inj G B (heq1.trans heq2.symm)
        subst hkeq
        exact hQ_disj j1 hj1 j2 hj2 hne k1 hk1 hk2
      · cases he2
    · cases he1
  -- Step 3: Build spliced subgraphs `H 0` and `H 1` of `G`.
  let inTiEdge : Fin 2 → Fin m → Bool := fun i e =>
    (List.finRange (contractEdges G A).length).any
      (fun idx => (contractEdgeMap G A idx == e) && (T' i).edges idx)
  have hinTiEdge_iff : ∀ (i : Fin 2) (e : Fin m),
      inTiEdge i e = true ↔
        ∃ idx : Fin (contractEdges G A).length,
          contractEdgeMap G A idx = e ∧ (T' i).edges idx = true := by
    intro i e
    dsimp only [inTiEdge]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro ⟨idx, _, h1, h2⟩; exact ⟨idx, h1, h2⟩
    · intro ⟨idx, h1, h2⟩; exact ⟨idx, mem_finRange idx, h1, h2⟩
  let hEdges : Fin 2 → Fin m → Bool := fun i e =>
    inTiEdge i e ||
    (List.finRange (contractEdges G B).length).any
      (fun j => inTiEdge i (contractEdgeMap G B j) && (qEdges j).any (fun e' => e' == e))
  let hVerts : Fin 2 → Fin n → Bool := fun i v =>
    (v == s) ||
    (!A v && (T' i).verts (contractProj A v)) ||
    (List.finRange m).any (fun e => hEdges i e && isIncident G v e)
  let H : Fin 2 → Subgraph G := fun i =>
    { verts := hVerts i
      edges := hEdges i
      u_mem := fun e he => by
        dsimp only [hVerts]
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨e, mem_finRange e, by
          simp [he, isIncident_of_isLink (isLink_self G e)]⟩
      v_mem := fun e he => by
        dsimp only [hVerts]
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨e, mem_finRange e, by
          simp [he, isIncident_of_isLink (isLink_symm (isLink_self G e))]⟩ }
  -- Helper: for every `i`, `s` is in `H i`, and every vertex `v` in `H i` reaches `s` in `H i`.
  have hs_in_H : ∀ i : Fin 2, (H i).verts s = true := by
    intro i
    change hVerts i s = true
    simp [hVerts]
  -- Helper: any `v` with `A v = false` and `(T' i).verts (contractProj A v) = true` reaches `s`.
  have hreach_outside : ∀ (i : Fin 2) (v : Fin n),
      A v = false → (T' i).verts (contractProj A v) = true → Nonempty (Walk (H i) v s) := by
    intro i v hAv hTv
    have ⟨w'⟩ := (hT'_trees i).1.2 (contractProj A v) vA hTv ((hT'_trees i).2.2 vA hvA_SA)
    have hnotvA : (contractProj A v == vA) = false := by
      cases hb : (contractProj A v == vA)
      · rfl
      · exact absurd (beq_iff_eq.mp hb) (contractProj_ne_of_not_mem A hAv)
    have ⟨u', v', idx0, hidx0, hlink0, pref, hu'f, hv't, _, hpref, _, hpref_sub⟩ :=
      w'.firstHit (fun x => x == vA) hnotvA (beq_self_eq_true vA)
    have hv'_eq : v' = vA := beq_iff_eq.mp hv't
    subst v'
    have hu'_ne : u' ≠ vA := fun heq => by simp [heq] at hu'f
    let e0 := contractEdgeMap G A idx0
    have he0_inTi : inTiEdge i e0 = true :=
      (hinTiEdge_iff i e0).mpr ⟨idx0, rfl, hidx0⟩
    have he0_H : (H i).edges e0 = true := by
      change hEdges i e0 = true
      simp [hEdges, he0_inTi]
    -- Lift `pref` into `H i`:
    have hpref_E : ∀ idx, idx ∈ pref.edgeList → (H i).edges (contractEdgeMap G A idx) = true := by
      intro idx hidx_mem
      have hidx_T : (T' i).edges idx = true := by
        suffices ∀ {a b : Fin ((outsideVerts A).length + 1)} (r : Walk (T' i) a b)
            (k : Fin (contractEdges G A).length), k ∈ r.edgeList → (T' i).edges k = true by
          exact this pref idx hidx_mem
        intro a b r
        induction r with
        | nil _ => intro _ hm; cases hm
        | cons e' he' _ _ ih =>
          intro k hm
          cases hm with
          | head => exact he'
          | tail _ hm' => exact ih k hm'
      change hEdges i (contractEdgeMap G A idx) = true
      have hin : inTiEdge i (contractEdgeMap G A idx) = true :=
        (hinTiEdge_iff i _).mpr ⟨idx, rfl, hidx_T⟩
      simp [hEdges, hin]
    have hpref_V : ∀ z', z' ∈ pref.vertList → z' ≠ vA := by
      intro z' hz' heq
      have hfz := hpref z' hz'
      simp [heq] at hfz
    have hv_H : (H i).verts (unprojOutside A v (contractProj A v)) = true := by
      rw [unprojOutside_contractProj A v hAv]
      change hVerts i v = true
      simp [hVerts, hAv, hTv]
    let wPref_raw := liftWalkOutside A v pref hpref_E hpref_V hv_H
    let u := unprojOutside A v u'
    let wPref : Walk (H i) v u :=
      unprojOutside_contractProj A v hAv ▸ wPref_raw
    -- Analyze crossing edge `e0` between `u` (`A u = false`) and `A`:
    have hAu : A u = false := unprojOutside_not_mem A v hu'_ne
    have hpu : contractProj A u = u' := contractProj_unprojOutside A v hu'_ne
    have hcross_e0 : G.crosses A e0 = true := by
      have hinc_vA : isIncident (contractShore G A) vA idx0 = true :=
        isIncident_of_isLink (isLink_symm hlink0)
      exact (contractShore_incident_vertex_iff G A idx0).mp hinc_vA
    have hnotbothB : !(B (G.u e0) && B (G.v e0)) = true := by
      unfold Multigraph.crosses at hcross_e0
      change !((!A (G.u e0)) && (!A (G.v e0))) = true
      cases hu0 : A (G.u e0) <;> cases hv0 : A (G.v e0) <;> simp_all
    have ⟨j0, hj0_eq⟩ := contractEdgeMap_surj G B hnotbothB
    have hj0_cross : GB.crosses (fun x => x == vB) j0 = true := by
      have hGB_loop : GB.isLoop j0 = false := contractShore_loopless B hloop j0
      rw [crosses_singleton_of_loopless hGB_loop]
      apply (contractShore_incident_vertex_iff G B j0).mpr
      rw [hj0_eq, crosses_compl G A e0]
      exact hcross_e0
    -- Lift `Q j0 hj0_cross` into `H i`:
    have hQ_E : ∀ k, k ∈ (Q j0 hj0_cross).edgeList → (H i).edges (contractEdgeMap G B k) = true := by
      intro k hk
      change hEdges i (contractEdgeMap G B k) = true
      apply Bool.or_eq_true_iff.mpr; right
      refine List.any_eq_true.mpr ⟨j0, mem_finRange j0, ?_⟩
      apply Bool.and_eq_true_iff.mpr
      refine ⟨hj0_eq.symm ▸ he0_inTi, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨contractEdgeMap G B k, ?_, beq_self_eq_true _⟩
      dsimp only [qEdges]
      simp only [hj0_cross, ↓reduceDIte]
      exact List.mem_map.mpr ⟨k, hk, rfl⟩
    have hQ_V : ∀ z', z' ∈ (Q j0 hj0_cross).vertList → z' ≠ vB := by
      intro z' hz' heq
      have hm := walk_verts_mem_of_mem_vertList (Q j0 hj0_cross) z' hz'
      unfold avoidVertSubgraph at hm
      simp [heq] at hm
    have hs_H' : (H i).verts (unprojOutside B s sB) = true := by
      rw [unprojOutside_contractProj B s hBs]
      exact hs_in_H i
    let wQ_raw := liftWalkOutside B s (Q j0 hj0_cross) hQ_E hQ_V hs_H'
    let a0 := unprojOutside B s (nonTargetEndpoint GB vB j0)
    let wQ : Walk (H i) s a0 :=
      unprojOutside_contractProj B s hBs ▸ wQ_raw
    -- Show `G.isLink e0 u a0`:
    have hl_e0 : G.isLink e0 u a0 := by
      dsimp only [GA] at hlink0
      unfold Multigraph.isLink contractShore at hlink0
      cases hlink0 with
      | inl h0 =>
        -- `contractProj A (G.u e0) = u'` and `contractProj A (G.v e0) = vA`
        have hAu0 : A (G.u e0) = false := by
          cases h1 : A (G.u e0)
          · rfl
          · exact absurd ((contractProj_of_mem A h1).symm.trans h0.1).symm hu'_ne
        have hAv0 : A (G.v e0) = true := (contractProj_eq_vertex_iff A (G.v e0)).mp h0.2
        have hu_eq : G.u e0 = u := contractProj_inj_outside A hAu0 hAu (h0.1.trans hpu.symm)
        have hBu0 : B (G.u e0) = true := by simp [B, setCompl, hAu0]
        have hBv0 : B (G.v e0) = false := by simp [B, setCompl, hAv0]
        have hGB_u : GB.u j0 = vB := by
          change contractProj B (G.u (contractEdgeMap G B j0)) = vB
          rw [hj0_eq]; exact contractProj_of_mem B hBu0
        have hGB_v : GB.v j0 = contractProj B (G.v e0) := by
          change contractProj B (G.v (contractEdgeMap G B j0)) = contractProj B (G.v e0)
          rw [hj0_eq]
        have ha0_eq : a0 = G.v e0 := by
          dsimp only [a0, nonTargetEndpoint]
          simp only [hGB_u, beq_self_eq_true, ↓reduceIte, hGB_v]
          exact unprojOutside_contractProj B s hBv0
        exact Or.inl ⟨hu_eq, ha0_eq.symm⟩
      | inr h0 =>
        -- `contractProj A (G.u e0) = vA` and `contractProj A (G.v e0) = u'`
        have hAu0 : A (G.u e0) = true := (contractProj_eq_vertex_iff A (G.u e0)).mp h0.1
        have hAv0 : A (G.v e0) = false := by
          cases h1 : A (G.v e0)
          · rfl
          · exact absurd ((contractProj_of_mem A h1).symm.trans h0.2).symm hu'_ne
        have hv_eq : G.v e0 = u := contractProj_inj_outside A hAv0 hAu (h0.2.trans hpu.symm)
        have hBu0 : B (G.u e0) = false := by simp [B, setCompl, hAu0]
        have hGB_u_ne : GB.u j0 ≠ vB := by
          change contractProj B (G.u (contractEdgeMap G B j0)) ≠ vB
          rw [hj0_eq]; exact contractProj_ne_of_not_mem B hBu0
        have hGB_u : GB.u j0 = contractProj B (G.u e0) := by
          change contractProj B (G.u (contractEdgeMap G B j0)) = contractProj B (G.u e0)
          rw [hj0_eq]
        have hbeq_f : (GB.u j0 == vB) = false := by
          cases hb : (GB.u j0 == vB)
          · rfl
          · exact absurd (beq_iff_eq.mp hb) hGB_u_ne
        have ha0_eq : a0 = G.u e0 := by
          dsimp only [a0, nonTargetEndpoint]
          rw [hbeq_f]
          simp only [Bool.false_eq_true, ↓reduceIte, hGB_u]
          exact unprojOutside_contractProj B s hBu0
        exact Or.inr ⟨ha0_eq.symm, hv_eq⟩
    exact ⟨wPref.append (.cons e0 he0_H hl_e0 wQ.reverse)⟩
  -- Now prove every vertex `v` in `H i` reaches `s` in `H i`.
  have hreach_all : ∀ (i : Fin 2) (v : Fin n),
      (H i).verts v = true → Nonempty (Walk (H i) v s) := by
    intro i v hv
    change hVerts i v = true at hv
    dsimp only [hVerts] at hv
    cases Bool.or_eq_true_iff.mp hv with
    | inl h12 =>
      cases Bool.or_eq_true_iff.mp h12 with
      | inl hvs =>
        have heq : v = s := beq_iff_eq.mp hvs
        subst heq
        exact ⟨.nil (hs_in_H i)⟩
      | inr hout =>
        have ⟨hnotA, hTv⟩ := Bool.and_eq_true_iff.mp hout
        have hAv : A v = false := by cases h1 : A v <;> simp_all
        exact hreach_outside i v hAv hTv
    | inr hinc_any =>
      have ⟨e, _, he_and⟩ := List.any_eq_true.mp hinc_any
      have ⟨heH, hinc⟩ := Bool.and_eq_true_iff.mp he_and
      have heH_orig := heH
      dsimp only [hEdges] at heH
      cases Bool.or_eq_true_iff.mp heH with
      | inl hTi =>
        have ⟨idx, hidx_eq, hidx_T⟩ := (hinTiEdge_iff i e).mp hTi
        let u := otherEndpoint G v e
        have hlink_vu : G.isLink e v u := isLink_otherEndpoint hinc
        cases hAv : A v
        · -- `v ∉ A`, so `contractProj A v` is an endpoint of `idx` in `GA`.
          have hTv : (T' i).verts (contractProj A v) = true := by
            cases hlink_vu with
            | inl hl =>
              have hu := (T' i).u_mem idx hidx_T
              change (T' i).verts (contractProj A (G.u (contractEdgeMap G A idx))) = true at hu
              rw [hidx_eq, hl.1] at hu; exact hu
            | inr hl =>
              have hv' := (T' i).v_mem idx hidx_T
              change (T' i).verts (contractProj A (G.v (contractEdgeMap G A idx))) = true at hv'
              rw [hidx_eq, hl.2] at hv'; exact hv'
          exact hreach_outside i v hAv hTv
        · -- `v ∈ A`, so the other endpoint `u` MUST satisfy `A u = false`!
          have hnotboth := contractEdgeMap_mem G A idx
          rw [hidx_eq] at hnotboth
          have hAu : A u = false := by
            cases hlink_vu with
            | inl hl => rw [hl.1, hl.2, hAv] at hnotboth; cases h1 : A u <;> simp_all
            | inr hl => rw [hl.1, hl.2, hAv] at hnotboth; cases h1 : A u <;> simp_all
          have hTu : (T' i).verts (contractProj A u) = true := by
            cases hlink_vu with
            | inl hl =>
              have hv' := (T' i).v_mem idx hidx_T
              change (T' i).verts (contractProj A (G.v (contractEdgeMap G A idx))) = true at hv'
              rw [hidx_eq, hl.2] at hv'; exact hv'
            | inr hl =>
              have hu := (T' i).u_mem idx hidx_T
              change (T' i).verts (contractProj A (G.u (contractEdgeMap G A idx))) = true at hu
              rw [hidx_eq, hl.1] at hu; exact hu
          have ⟨wu⟩ := hreach_outside i u hAu hTu
          exact ⟨.cons e heH_orig hlink_vu wu⟩
      | inr hQ_any =>
        have ⟨j, _, hj_and⟩ := List.any_eq_true.mp hQ_any
        have ⟨hj_inTi, he_inQ⟩ := Bool.and_eq_true_iff.mp hj_and
        have ⟨e', he'_mem, he'_eq⟩ := List.any_eq_true.mp he_inQ
        have he_q : e ∈ qEdges j := beq_iff_eq.mp he'_eq ▸ he'_mem
        have hj_cross : GB.crosses (fun x => x == vB) j = true := by
          dsimp only [qEdges] at he_q
          split at he_q
          · assumption
          · cases he_q
        -- Lift `Q j hj_cross` into `H i` and use `walk_vertList_reaches_start`!
        have hQ_E : ∀ k, k ∈ (Q j hj_cross).edgeList → (H i).edges (contractEdgeMap G B k) = true := by
          intro k hk
          change hEdges i (contractEdgeMap G B k) = true
          apply Bool.or_eq_true_iff.mpr; right
          refine List.any_eq_true.mpr ⟨j, mem_finRange j, ?_⟩
          apply Bool.and_eq_true_iff.mpr
          refine ⟨hj_inTi, ?_⟩
          apply List.any_eq_true.mpr
          refine ⟨contractEdgeMap G B k, ?_, beq_self_eq_true _⟩
          dsimp only [qEdges]
          simp only [hj_cross, ↓reduceDIte]
          exact List.mem_map.mpr ⟨k, hk, rfl⟩
        have hQ_V : ∀ z', z' ∈ (Q j hj_cross).vertList → z' ≠ vB := by
          intro z' hz' heq
          have hm := walk_verts_mem_of_mem_vertList (Q j hj_cross) z' hz'
          unfold avoidVertSubgraph at hm
          simp [heq] at hm
        have hs_H' : (H i).verts (unprojOutside B s sB) = true := by
          rw [unprojOutside_contractProj B s hBs]
          exact hs_in_H i
        let wQ := liftWalkOutside B s (Q j hj_cross) hQ_E hQ_V hs_H'
        have he_wQ : e ∈ wQ.edgeList := by
          rw [liftWalkOutside_edgeList]
          dsimp only [qEdges] at he_q
          simp only [hj_cross, ↓reduceDIte] at he_q
          exact he_q
        have hv_wQ : v ∈ wQ.vertList :=
          (wQ.endpoints_mem_vertList he_wQ (isLink_otherEndpoint hinc)).1
        have ⟨wv⟩ := walk_vertList_reaches_start wQ v hv_wQ
        exact ⟨unprojOutside_contractProj B s hBs ▸ wv⟩
  -- Step 4: Verify `H 0` and `H 1` are connected, contain `S`, and are edge-disjoint.
  have hH_conn : ∀ i : Fin 2, (H i).IsConnected := by
    intro i
    refine ⟨⟨s, hs_in_H i⟩, fun x y hx hy => ?_⟩
    have ⟨wx⟩ := hreach_all i x hx
    have ⟨wy⟩ := hreach_all i y hy
    exact ⟨wx.append wy.reverse⟩
  have hH_S : ∀ (i : Fin 2) (x : Fin n), S x = true → (H i).verts x = true := by
    intro i x hSx
    change hVerts i x = true
    cases hAx : A x
    · apply Bool.or_eq_true_iff.mpr; left
      apply Bool.or_eq_true_iff.mpr; right
      have hSx' : SA (contractProj A x) = true :=
        (contractTerminals_iff A S _).mpr ⟨x, rfl, hSx⟩
      simp [hAx, (hT'_trees i).2.2 (contractProj A x) hSx']
    · have hxs : x = s := (hs_iff x).mp (by simp [setInter, hAx, hSx])
      subst hxs
      exact hs_in_H i
  have hH_disj : ∀ e : Fin m, (H ⟨0, by omega⟩).edges e = true →
      (H ⟨1, by omega⟩).edges e = false := by
    intro e he0
    cases he1 : (H ⟨1, by omega⟩).edges e
    · rfl
    · exfalso
      have hne01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by
        intro heq; have := congrArg Fin.val heq; simp at this
      have hTi_disj : ∀ e', inTiEdge ⟨0, by omega⟩ e' = true →
          inTiEdge ⟨1, by omega⟩ e' = true → False := by
        intro e' h0 h1
        have ⟨idx0, heq0, hT0⟩ := (hinTiEdge_iff _ e').mp h0
        have ⟨idx1, heq1, hT1⟩ := (hinTiEdge_iff _ e').mp h1
        have hidx : idx0 = idx1 := contractEdgeMap_inj G A (heq0.trans heq1.symm)
        subst hidx
        have hfalse := hT'_disj ⟨0, by omega⟩ ⟨1, by omega⟩ hne01 idx0 hT0
        rw [hfalse] at hT1; cases hT1
      have hTi_not_A : ∀ i e', inTiEdge i e' = true →
          ¬ (A (G.u e') = true ∧ A (G.v e') = true) := by
        intro i e' hTi ⟨hAu', hAv'⟩
        have ⟨idx, heq, _⟩ := (hinTiEdge_iff i e').mp hTi
        have hm := contractEdgeMap_mem G A idx
        rw [heq, hAu', hAv'] at hm
        cases hm
      change hEdges ⟨0, by omega⟩ e = true at he0
      change hEdges ⟨1, by omega⟩ e = true at he1
      dsimp only [hEdges] at he0 he1
      cases Bool.or_eq_true_iff.mp he0 with
      | inl h0_Ti =>
        cases Bool.or_eq_true_iff.mp he1 with
        | inl h1_Ti => exact hTi_disj e h0_Ti h1_Ti
        | inr h1_Q =>
          have ⟨j1, _, hj1⟩ := List.any_eq_true.mp h1_Q
          have ⟨_, he1_q⟩ := Bool.and_eq_true_iff.mp hj1
          have ⟨e', he'_m, he'_eq⟩ := List.any_eq_true.mp he1_q
          exact hTi_not_A ⟨0, by omega⟩ e h0_Ti (hqEdges_in_A j1 e (beq_iff_eq.mp he'_eq ▸ he'_m))
      | inr h0_Q =>
        have ⟨j0, _, hj0⟩ := List.any_eq_true.mp h0_Q
        have ⟨hj0_Ti, he0_q⟩ := Bool.and_eq_true_iff.mp hj0
        have ⟨e0', he0'_m, he0'_eq⟩ := List.any_eq_true.mp he0_q
        have he_q0 : e ∈ qEdges j0 := beq_iff_eq.mp he0'_eq ▸ he0'_m
        cases Bool.or_eq_true_iff.mp he1 with
        | inl h1_Ti => exact hTi_not_A ⟨1, by omega⟩ e h1_Ti (hqEdges_in_A j0 e he_q0)
        | inr h1_Q =>
          have ⟨j1, _, hj1⟩ := List.any_eq_true.mp h1_Q
          have ⟨hj1_Ti, he1_q⟩ := Bool.and_eq_true_iff.mp hj1
          have ⟨e1', he1'_m, he1'_eq⟩ := List.any_eq_true.mp he1_q
          have he_q1 : e ∈ qEdges j1 := beq_iff_eq.mp he1'_eq ▸ he1'_m
          by_cases hjeq : j0 = j1
          · subst hjeq
            exact hTi_disj (contractEdgeMap G B j0) hj0_Ti hj1_Ti
          · exact hqEdges_disj j0 j1 hjeq e he_q0 he_q1
  exact h.noPack (packing2_of_edgeDisjoint_connected (H ⟨0, by omega⟩) (H ⟨1, by omega⟩)
    (hH_conn ⟨0, by omega⟩) (hH_conn ⟨1, by omega⟩)
    (hH_S ⟨0, by omega⟩) (hH_S ⟨1, by omega⟩) hH_disj)

/-! ## 5. Nontrivial Tight 6-Cut & Lemmas 5(1–2) and 6 (`A_independent.md`) -/

/-- A nontrivial tight 6-cut shore: `|A ∩ S| ≥ 2`, `|Aᶜ ∩ S| ≥ 2`, and `|δ_G(A)| = 6`. -/
def IsNontrivialTight6Cut {n m : Nat} (G : Multigraph n m) (S A : Fin n → Bool) : Prop :=
  2 ≤ setCard (setInter A S) ∧ 2 ≤ setCard (setInter (setCompl A) S) ∧ G.cutSize A = 6

/-- Lemma 5(1–2) of `A_independent.md`: if a minimal counterexample has no nontrivial
    tight 6-cut, then `W = V \ S` is an independent set (every edge hits `S`). -/
theorem minCE_steiner_indep_of_no_nontrivial {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (h : IsMinCounterexample G S)
    (hno : ¬ ∃ A : Fin n → Bool, IsNontrivialTight6Cut G S A) :
    ∀ e : Fin m, S (G.u e) = true ∨ S (G.v e) = true := by
  intro e
  have ⟨X, hX, hcross, hcut⟩ := minCE_edgeCritical h e
  have h1_pos : 0 < setCard (setInter X S) := by
    have ⟨s, hSs, hXs⟩ := hX.1
    exact (setCard_pos_iff (setInter X S)).mpr ⟨s, by simp [setInter, hXs, hSs]⟩
  have h2_pos : 0 < setCard (setInter (setCompl X) S) := by
    have ⟨t, hSt, hXt⟩ := hX.2
    exact (setCard_pos_iff (setInter (setCompl X) S)).mpr ⟨t, by simp [setInter, setCompl, hXt, hSt]⟩
  -- Helper: if `Y` is a tight 6-cut with `|Y ∩ S| = 1` crossed by `e`, then `e` hits `S`.
  have hsingleton_hits : ∀ Y : Fin n → Bool,
      setCard (setInter Y S) = 1 → G.cutSize Y = 6 → G.crosses Y e = true →
      S (G.u e) = true ∨ S (G.v e) = true := by
    intro Y hY1 hYcut hYcross
    have hY_le : setCard Y ≤ 1 := by
      apply Classical.byContradiction
      intro hnot
      exact minCE_no_singleton_shore h Y hY1 (by omega) hYcut
    have hY_pos : 0 < setCard Y := by
      have ⟨s, hs⟩ := (setCard_pos_iff (setInter Y S)).mp (by omega)
      exact (setCard_pos_iff Y).mpr ⟨s, (Bool.and_eq_true_iff.mp hs).1⟩
    have hY_eq1 : setCard Y = 1 := by omega
    have ⟨s, hs_iff⟩ := (setCard_eq_one_iff Y).mp hY_eq1
    have ⟨s', hs'⟩ := (setCard_pos_iff (setInter Y S)).mp (by omega)
    have ⟨hYs', hSs'⟩ := Bool.and_eq_true_iff.mp hs'
    have hss' : s' = s := (hs_iff s').mp hYs'
    have hSs : S s = true := hss' ▸ hSs'
    unfold Multigraph.crosses at hYcross
    cases hYu : Y (G.u e)
    · cases hYv : Y (G.v e)
      · simp [hYu, hYv] at hYcross
      · exact Or.inr (((hs_iff (G.v e)).mp hYv).symm ▸ hSs)
    · exact Or.inl (((hs_iff (G.u e)).mp hYu).symm ▸ hSs)
  by_cases hX2 : 2 ≤ setCard (setInter X S)
  · by_cases hXc2 : 2 ≤ setCard (setInter (setCompl X) S)
    · exact absurd ⟨X, hX2, hXc2, hcut⟩ hno
    · exact hsingleton_hits (setCompl X) (by omega) (by rw [cutSize_compl, hcut])
        (by rw [crosses_compl]; exact hcross)
  · exact hsingleton_hits X (by omega) hcut hcross

private theorem exists_min_nat {α : Type u} (P : α → Prop) (f : α → Nat)
    (hex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  suffices ∀ k : Nat, (∃ x, P x ∧ f x ≤ k) → ∃ x, P x ∧ ∀ y, P y → f x ≤ f y by
    have ⟨x0, hx0⟩ := hex
    exact this (f x0) ⟨x0, hx0, Nat.le_refl _⟩
  intro k
  induction k with
  | zero =>
    intro ⟨x, hx, hfx⟩
    exact ⟨x, hx, fun _ _ => by omega⟩
  | succ k ih =>
    intro ⟨x, hx, hfx⟩
    cases Classical.em (∃ y, P y ∧ f y ≤ k) with
    | inl hle => exact ih hle
    | inr hnot =>
      refine ⟨x, hx, fun y hy => ?_⟩
      by_cases h : f y ≤ k
      · exact absurd ⟨y, hy, h⟩ hnot
      · omega

/-- If a nontrivial tight 6-cut exists, there exists one minimizing `setCard A`. -/
theorem minCE_exists_minimal_nontrivial {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (hex : ∃ A : Fin n → Bool, IsNontrivialTight6Cut G S A) :
    ∃ A : Fin n → Bool, IsNontrivialTight6Cut G S A ∧
      ∀ A' : Fin n → Bool, IsNontrivialTight6Cut G S A' → setCard A ≤ setCard A' :=
  exists_min_nat (IsNontrivialTight6Cut G S) setCard hex

/-- Lemma 6(1) of `A_independent.md`: in a card-minimal nontrivial tight 6-cut shore `A`,
    `A ∩ W` is an independent set (every edge inside `A` hits `S`). -/
theorem minCE_minimal_shore_steiner_indep {n m : Nat} {G : Multigraph n m} {S A : Fin n → Bool}
    (h : IsMinCounterexample G S)
    (hA : IsNontrivialTight6Cut G S A)
    (hmin : ∀ A' : Fin n → Bool, IsNontrivialTight6Cut G S A' → setCard A ≤ setCard A') :
    ∀ e : Fin m, A (G.u e) = true → A (G.v e) = true →
      S (G.u e) = true ∨ S (G.v e) = true := by
  intro e hAu hAv
  cases hSu : S (G.u e)
  · cases hSv : S (G.v e)
    · exfalso
      have ⟨X0, hX0, hcross0, hcut0⟩ := minCE_edgeCritical h e
      have hA_term : IsTerminalCut S A := by
        have ⟨s1, hs1⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
        have ⟨s2, hs2⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by have := hA.2.1; omega)
        have ⟨hA1, hS1⟩ := Bool.and_eq_true_iff.mp hs1
        have ⟨hA2, hS2⟩ := Bool.and_eq_true_iff.mp hs2
        exact ⟨⟨s1, hS1, hA1⟩, ⟨s2, hS2, by unfold setCompl at hA2; cases h1 : A s2 <;> simp_all⟩⟩
      -- Orient `X` (as `X0` or `setCompl X0`) so `A ∩ X` and `A ∪ X` are both `S`-separating.
      have ⟨X, hX_cut, hX_cross, hInter_term, hUnion_term⟩ :
          ∃ X : Fin n → Bool, G.cutSize X = 6 ∧ G.crosses X e = true ∧
            IsTerminalCut S (setInter A X) ∧ IsTerminalCut S (setUnion A X) := by
        cases terminal_cut_uncrossing S A X0 hA_term hX0 with
        | inl hIU => exact ⟨X0, hcut0, hcross0, hIU.1, hIU.2⟩
        | inr hDD =>
          refine ⟨setCompl X0, by rw [cutSize_compl, hcut0],
            by rw [crosses_compl]; exact hcross0, ?_, ?_⟩
          · -- `setInter A (setCompl X0)` = `setDiff A X0`
            exact hDD.1
          · -- `setUnion A (setCompl X0)` = `setCompl (setDiff X0 A)`
            have ⟨⟨s1, hS1, hD1⟩, ⟨s2, hS2, hD2⟩⟩ := (isTerminalCut_compl S (setDiff X0 A)).mpr hDD.2
            refine ⟨⟨s1, hS1, ?_⟩, ⟨s2, hS2, ?_⟩⟩
            · unfold setUnion setCompl; unfold setCompl setDiff at hD1
              cases hAs1 : A s1 <;> cases hXs1 : X0 s1 <;> simp_all
            · unfold setUnion setCompl; unfold setCompl setDiff at hD2
              cases hAs2 : A s2 <;> cases hXs2 : X0 s2 <;> simp_all
      -- Submodularity forces `|δ(A ∩ X)| = 6`.
      have hsub := cut_submodularity G A X
      have hge_inter := h.conn (setInter A X) hInter_term
      have hge_union := h.conn (setUnion A X) hUnion_term
      have hcut_Y : G.cutSize (setInter A X) = 6 := by
        have := hA.2.2; omega
      let Y := setInter A X
      -- Since `e` crosses `X` with both endpoints in `A ∩ W`, one endpoint is in `Y` and one in `A \ Y`.
      have ⟨w_in, w_out, hYin, hSin, hAout, hYout⟩ :
          ∃ w_in w_out : Fin n,
            Y w_in = true ∧ S w_in = false ∧ A w_out = true ∧ Y w_out = false := by
        unfold Multigraph.crosses at hX_cross
        cases hXu : X (G.u e) <;> cases hXv : X (G.v e)
        · simp [hXu, hXv] at hX_cross
        · exact ⟨G.v e, G.u e, by simp [Y, setInter, hAv, hXv], hSv, hAu, by simp [Y, setInter, hXu]⟩
        · exact ⟨G.u e, G.v e, by simp [Y, setInter, hAu, hXu], hSu, hAv, by simp [Y, setInter, hXv]⟩
        · simp [hXu, hXv] at hX_cross
      have hY_lt_A : setCard Y < setCard A :=
        setCard_lt (fun v hv => (Bool.and_eq_true_iff.mp hv).1) ⟨w_out, hAout, hYout⟩
      have hYc_ge2 : 2 ≤ setCard (setInter (setCompl Y) S) := by
        have hle : setCard (setInter (setCompl A) S) ≤ setCard (setInter (setCompl Y) S) := by
          apply setCard_le
          intro v hv
          have ⟨hAv', hSv'⟩ := Bool.and_eq_true_iff.mp hv
          unfold setCompl at hAv'
          have hAf : A v = false := by cases h1 : A v <;> simp_all
          simp [setInter, setCompl, Y, hAf, hSv']
        have := hA.2.1; omega
      have hYS_pos : 0 < setCard (setInter Y S) := by
        have ⟨s1, hS1, hY1⟩ := hInter_term.1
        exact (setCard_pos_iff (setInter Y S)).mpr ⟨s1, by simp [setInter, Y, hY1, hS1]⟩
      by_cases hYS2 : 2 ≤ setCard (setInter Y S)
      · have hleA := hmin Y ⟨hYS2, hYc_ge2, hcut_Y⟩
        omega
      · have hYS1 : setCard (setInter Y S) = 1 := by omega
        have ⟨s1, hS1, hY1⟩ := hInter_term.1
        have hne_sw : s1 ≠ w_in := fun heq => by rw [heq, hSin] at hS1; cases hS1
        have hY_ge2 : 2 ≤ setCard Y :=
          (setCard_ge_two_iff Y).mpr ⟨s1, w_in, hne_sw, hY1, hYin⟩
        exact minCE_no_singleton_shore h Y hYS1 hY_ge2 hcut_Y
    · exact Or.inr rfl
  · exact Or.inl rfl

/-- Lemma 6(2) of `A_independent.md`: every Steiner vertex `w ∈ A ∩ W` in a nontrivial
    tight 6-cut shore `A` has at most 1 edge crossing `A` into `Aᶜ`. -/
theorem minCE_minimal_shore_boundary_le_one {n m : Nat} {G : Multigraph n m}
    {S A : Fin n → Bool}
    (h : IsMinCounterexample G S)
    (hA : IsNontrivialTight6Cut G S A)
    {w : Fin n} (hAw : A w = true) (hwS : S w = false) :
    G.crossEdges (fun x => x == w) (setCompl A) ≤ 1 := by
  have hloop := minCE_loopless h
  have hdeg3 : cutDeg G w = 3 := minCE_steiner_deg3 h w hwS
  let singW : Fin n → Bool := fun x => x == w
  let A' : Fin n → Bool := setDiff A singW
  -- `A'` still separates `S` (since `S w = false`).
  have hA'_term : IsTerminalCut S A' := by
    have ⟨s1, hs1⟩ := (setCard_pos_iff (setInter A S)).mp (by have := hA.1; omega)
    have ⟨s2, hs2⟩ := (setCard_pos_iff (setInter (setCompl A) S)).mp (by have := hA.2.1; omega)
    have ⟨hA1, hS1⟩ := Bool.and_eq_true_iff.mp hs1
    have ⟨hA2, hS2⟩ := Bool.and_eq_true_iff.mp hs2
    have hs1_ne : s1 ≠ w := fun heq => by rw [heq, hwS] at hS1; cases hS1
    have hA2f : A s2 = false := by unfold setCompl at hA2; cases h1 : A s2 <;> simp_all
    refine ⟨⟨s1, hS1, ?_⟩, ⟨s2, hS2, ?_⟩⟩
    · simp [A', setDiff, singW, hA1]
      exact hs1_ne
    · simp [A', setDiff, hA2f]
  have hA'_ge6 : 6 ≤ G.cutSize A' := h.conn A' hA'_term
  -- `setInter A singW` agrees pointwise with `singW` (since `A w = true`).
  have hinter_eq : ∀ x : Fin n, setInter A singW x = singW x := by
    intro x
    unfold setInter
    dsimp only [singW]
    cases hb : (x == w)
    · simp
    · rw [beq_iff_eq.mp hb, hAw]; simp
  have hcut_inter : G.cutSize (setInter A singW) = 3 := by
    rw [cutSize_congr G hinter_eq]
    exact hdeg3
  have hcross_inter : G.crossEdges (setInter A singW) A' = G.crossEdges singW A' := by
    unfold Multigraph.crossEdges Multigraph.crossesBetween
    apply countP_congr
    intro e _
    rw [hinter_eq (G.u e), hinter_eq (G.v e)]
  have hpart := cut_partition_add G A singW
  rw [hcut_inter, hA.2.2, hcross_inter] at hpart
  change 3 + G.cutSize A' = 6 + 2 * G.crossEdges singW A' at hpart
  -- Decompose `cutDeg G w = crossEdges singW A' + crossEdges singW (setCompl A)`.
  have hdecomp : cutDeg G w = G.crossEdges singW A' + G.crossEdges singW (setCompl A) := by
    unfold cutDeg Multigraph.cutSize Multigraph.crossEdges
    suffices ∀ l : List (Fin m),
        (∀ e ∈ l, G.isLoop e = false) →
        l.countP (G.crosses singW) =
          l.countP (G.crossesBetween singW A') +
          l.countP (G.crossesBetween singW (setCompl A)) by
      exact this (List.finRange m) (fun e _ => hloop e)
    intro l
    induction l with
    | nil => intro _; rfl
    | cons e tl ih =>
      intro hl
      have he_nl := hl e (List.Mem.head _)
      have iht := ih (fun e' he' => hl e' (List.Mem.tail _ he'))
      simp only [countP_cons_b2n]
      have hpt : b2n (G.crosses singW e) =
          b2n (G.crossesBetween singW A' e) +
          b2n (G.crossesBetween singW (setCompl A) e) := by
        dsimp only [singW, A']
        unfold Multigraph.crosses Multigraph.crossesBetween setDiff setCompl
        dsimp only
        unfold Multigraph.isLoop at he_nl
        cases hu : (G.u e == w) <;> cases hv : (G.v e == w)
        · cases A (G.u e) <;> cases A (G.v e) <;> rfl
        · cases A (G.u e) <;> cases A (G.v e) <;> rfl
        · cases A (G.u e) <;> cases A (G.v e) <;> rfl
        · exfalso
          have h1 : G.u e = w := beq_iff_eq.mp hu
          have h2 : G.v e = w := beq_iff_eq.mp hv
          rw [h1, h2, beq_self_eq_true] at he_nl
          cases he_nl
      omega
  change G.crossEdges singW (setCompl A) ≤ 1
  omega

/-- Corollary of Lemma 6: every Steiner vertex `w ∈ A ∩ W` in a card-minimal nontrivial
    tight 6-cut shore `A` either has all 3 distinct neighbors in `A ∩ S`, or has 1 unique
    edge `ew` to `Aᶜ` and its other 2 distinct neighbors in `A ∩ S`. -/
theorem minCE_minimal_shore_steiner_neighbors {n m : Nat} {G : Multigraph n m}
    {S A : Fin n → Bool}
    (h : IsMinCounterexample G S)
    (hA : IsNontrivialTight6Cut G S A)
    (hmin : ∀ A' : Fin n → Bool, IsNontrivialTight6Cut G S A' → setCard A ≤ setCard A')
    {w : Fin n} (hAw : A w = true) (hwS : S w = false) :
    (∃ (e1 e2 e3 : Fin m) (x1 x2 x3 : Fin n),
      e1 ≠ e2 ∧ e1 ≠ e3 ∧ e2 ≠ e3 ∧
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧
      G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧ G.isLink e3 w x3 ∧
      A x1 = true ∧ S x1 = true ∧
      A x2 = true ∧ S x2 = true ∧
      A x3 = true ∧ S x3 = true ∧
      (∀ e : Fin m, isIncident G w e = true → e = e1 ∨ e = e2 ∨ e = e3))
    ∨
    (∃ (ew e1 e2 : Fin m) (y x1 x2 : Fin n),
      ew ≠ e1 ∧ ew ≠ e2 ∧ e1 ≠ e2 ∧
      x1 ≠ x2 ∧
      G.isLink ew w y ∧ G.isLink e1 w x1 ∧ G.isLink e2 w x2 ∧
      A y = false ∧
      A x1 = true ∧ S x1 = true ∧
      A x2 = true ∧ S x2 = true ∧
      (∀ e : Fin m, isIncident G w e = true → e = ew ∨ e = e1 ∨ e = e2)) := by
  have ⟨e1, e2, e3, x1, x2, x3,
        hne12, hne13, hne23, hnx12, hnx13, hnx23, _, _, _,
        hl1, hl2, hl3, hall⟩ := minCE_steiner_three_edges h hwS
  have hle1 := minCE_minimal_shore_boundary_le_one h hA hAw hwS
  -- Any neighbor `x` of `w` in `A` must be a terminal in `S` (since `A ∩ W` is independent).
  have hS_of_A : ∀ (e : Fin m) (x : Fin n),
      G.isLink e w x → A x = true → S x = true := by
    intro e x hl hAx
    have ⟨hAu, hAv⟩ : A (G.u e) = true ∧ A (G.v e) = true := by
      cases hl with
      | inl h => exact ⟨by rw [h.1]; exact hAw, by rw [h.2]; exact hAx⟩
      | inr h => exact ⟨by rw [h.1]; exact hAx, by rw [h.2]; exact hAw⟩
    cases minCE_minimal_shore_steiner_indep h hA hmin e hAu hAv with
    | inl hSu =>
      cases hl with
      | inl h => rw [h.1, hwS] at hSu; cases hSu
      | inr h => exact h.1 ▸ hSu
    | inr hSv =>
      cases hl with
      | inl h => exact h.2 ▸ hSv
      | inr h => rw [h.2, hwS] at hSv; cases hSv
  -- Two distinct incident edges at `w` cannot both go to `Aᶜ` (contradicts `boundary_le_one`).
  have hnot_two_out : ∀ (ea eb : Fin m) (xa xb : Fin n),
      ea ≠ eb → G.isLink ea w xa → G.isLink eb w xb →
      A xa = false → A xb = false → False := by
    intro ea eb xa xb hne hla hlb hAa hAb
    have hca : G.crossesBetween (fun x => x == w) (setCompl A) ea = true := by
      unfold Multigraph.crossesBetween setCompl
      cases hla with
      | inl h => rw [h.1, h.2, hAa]; simp
      | inr h => rw [h.1, h.2, hAa]; simp
    have hcb : G.crossesBetween (fun x => x == w) (setCompl A) eb = true := by
      unfold Multigraph.crossesBetween setCompl
      cases hlb with
      | inl h => rw [h.1, h.2, hAb]; simp
      | inr h => rw [h.1, h.2, hAb]; simp
    have hrem := countP_remove_two (G.crossesBetween (fun x => x == w) (setCompl A))
      (noDup_finRange m) (mem_finRange ea) (mem_finRange eb) hne
    rw [hca, hcb] at hrem
    change _ + 1 + 1 = G.crossEdges (fun x => x == w) (setCompl A) at hrem
    omega
  cases hA1 : A x1 <;> cases hA2 : A x2 <;> cases hA3 : A x3
  · exact False.elim (hnot_two_out e1 e2 x1 x2 hne12 hl1 hl2 hA1 hA2)
  · exact False.elim (hnot_two_out e1 e2 x1 x2 hne12 hl1 hl2 hA1 hA2)
  · exact False.elim (hnot_two_out e1 e3 x1 x3 hne13 hl1 hl3 hA1 hA3)
  · exact Or.inr ⟨e1, e2, e3, x1, x2, x3,
      hne12, hne13, hne23, hnx23,
      hl1, hl2, hl3, hA1,
      hA2, hS_of_A e2 x2 hl2 hA2,
      hA3, hS_of_A e3 x3 hl3 hA3,
      hall⟩
  · exact False.elim (hnot_two_out e2 e3 x2 x3 hne23 hl2 hl3 hA2 hA3)
  · exact Or.inr ⟨e2, e1, e3, x2, x1, x3,
      hne12.symm, hne23, hne13, hnx13,
      hl2, hl1, hl3, hA2,
      hA1, hS_of_A e1 x1 hl1 hA1,
      hA3, hS_of_A e3 x3 hl3 hA3,
      fun e he => by
        rcases hall e he with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)⟩
  · exact Or.inr ⟨e3, e1, e2, x3, x1, x2,
      hne13.symm, hne23.symm, hne12, hnx12,
      hl3, hl1, hl2, hA3,
      hA1, hS_of_A e1 x1 hl1 hA1,
      hA2, hS_of_A e2 x2 hl2 hA2,
      fun e he => by
        rcases hall e he with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl⟩
  · exact Or.inl ⟨e1, e2, e3, x1, x2, x3,
      hne12, hne13, hne23, hnx12, hnx13, hnx23,
      hl1, hl2, hl3,
      hA1, hS_of_A e1 x1 hl1 hA1,
      hA2, hS_of_A e2 x2 hl2 hA2,
      hA3, hS_of_A e3 x3 hl3 hA3,
      hall⟩

end Kriesell
