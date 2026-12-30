/-
  Kriesell/OddSplitting.lean
  Self-contained elementary proof of terminal-cut splitting-off for ALL `L : Nat`
  (both even and odd `L`, integrated with `Kriesell.GraphOps` for all `L ≥ 2`).

  Pure Lean 4 core (`import Kriesell.SplittingOff` only): zero Mathlib imports,
  zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Kriesell.SplittingOff

namespace Kriesell

open KriesellPilot

/-! ## 1. All-`L` Replacement for Lemma 5 & Corollary 5.1 (No Parity Hypothesis!) -/

/-- Generalized Lemma 5 (all `L : Nat`, even or odd):
When `A, B` are dangerous sets intersecting in a tight set `T` (`d(w, T) ≥ 1`)
such that both `A \ T` and `B \ T` separate `S`, equality in partition-additivity
and the 3-way disjoint exterior bound forces `(D2)` directly.
(For even `L`, the linear system is infeasible and `(D2)` holds vacuously;
for odd `L = 2r + 1`, equality forces `e(T, A \ T) = e(T, B \ T) = r`,
`e(T, (A ∪ B)ᶜ) = e(w, T) = 1`, `d(A) = d(B) = L + 1`, and `d(A \ T) = d(B \ T) = L`.) -/
theorem forces_d2_of_u2_terminal_diffs {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T A B : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT : Tight G S L w T)
    (hTw : 1 ≤ G.crossEdges (singleton w) T)
    (hA : Dangerous G S L w A) (hB : Dangerous G S L w B)
    (hTA : setSubset T A) (hTB : setSubset T B)
    (hAB : ∀ x : Fin n, setInter A B x = T x)
    (hcutA : IsTerminalCut S (setDiff A T))
    (hcutB : IsTerminalCut S (setDiff B T)) :
    G.cutSize A = L + 1 ∧ G.cutSize B = L + 1 ∧
      Tight G S L w (setDiff A B) ∧ Tight G S L w (setDiff B A) ∧
      G.crossEdges (setInter A B) (setCompl (setUnion A B)) = 1 ∧
      G.crossEdges (singleton w) (setInter A B) = 1 := by
  have hAT_eq : ∀ x : Fin n, setInter A T x = T x := by
    intro x
    cases hTx : T x
    · simp [setInter, hTx]
    · simp [setInter, hTx, hTA x hTx]
  have hBT_eq : ∀ x : Fin n, setInter B T x = T x := by
    intro x
    cases hTx : T x
    · simp [setInter, hTx]
    · simp [setInter, hTx, hTB x hTx]
  have hpartA := cut_partition_add G A T
  rw [cutSize_congr G hAT_eq, crossEdges_congr G hAT_eq (fun _ => rfl)] at hpartA
  have hpartB := cut_partition_add G B T
  rw [cutSize_congr G hBT_eq, crossEdges_congr G hBT_eq (fun _ => rfl)] at hpartB
  have hTd := hT.2
  have hAd := hA.2
  have hBd := hB.2
  have hAge : L ≤ G.cutSize (setDiff A T) := hconn _ hcutA
  have hBge : L ≤ G.cutSize (setDiff B T) := hconn _ hcutB
  have hsum : G.crossEdges T (setDiff A T) + G.crossEdges T (setDiff B T) +
      G.crossEdges T (setCompl (setUnion A B)) ≤ G.cutSize T := by
    apply crossEdges_add3_le_cutSize G T (setDiff A T) (setDiff B T) (setCompl (setUnion A B))
    · intro x hx; simp [setDiff, hx]
    · intro x hx; simp [setDiff, hx]
    · intro x hx; simp [setCompl, setUnion, hTA x hx]
    · intro x hx
      have ⟨hAx, hTx⟩ := Bool.and_eq_true_iff.mp hx
      have hABx := hAB x
      unfold setInter at hABx
      cases hBx : B x
      · simp [setDiff, hBx]
      · exfalso
        rw [hAx, hBx] at hABx
        simp at hABx
        simp [hABx] at hTx
    · intro x hx
      have ⟨hAx, _⟩ := Bool.and_eq_true_iff.mp hx
      simp [setCompl, setUnion, hAx]
    · intro x hx
      have ⟨hBx, _⟩ := Bool.and_eq_true_iff.mp hx
      simp [setCompl, setUnion, hBx]
  have hw_le : G.crossEdges (singleton w) T ≤ G.crossEdges T (setCompl (setUnion A B)) := by
    rw [crossEdges_comm G (singleton w) T]
    apply crossEdges_le_of_subsets G (fun _ h => h)
    intro x hx
    have hxw : x = w := (singleton_eq_true_iff w x).mp hx
    subst hxw
    simp [setCompl, setUnion, hA.1.1, hB.1.1]
  have hdiffAB : ∀ x : Fin n, setDiff A B x = setDiff A T x := by
    intro x
    have hABx := hAB x
    unfold setInter at hABx
    unfold setDiff
    rw [← hABx]
    cases A x <;> cases B x <;> rfl
  have hdiffBA : ∀ x : Fin n, setDiff B A x = setDiff B T x := by
    intro x
    have hABx := hAB x
    unfold setInter at hABx
    unfold setDiff
    rw [← hABx]
    cases A x <;> cases B x <;> rfl
  have hcutAB : IsTerminalCut S (setDiff A B) := by
    have ⟨⟨s, hs, h1⟩, ⟨t, ht, h2⟩⟩ := hcutA
    exact ⟨⟨s, hs, by rw [hdiffAB s]; exact h1⟩, ⟨t, ht, by rw [hdiffAB t]; exact h2⟩⟩
  have hcutBA : IsTerminalCut S (setDiff B A) := by
    have ⟨⟨s, hs, h1⟩, ⟨t, ht, h2⟩⟩ := hcutB
    exact ⟨⟨s, hs, by rw [hdiffBA s]; exact h1⟩, ⟨t, ht, by rw [hdiffBA t]; exact h2⟩⟩
  refine ⟨by omega, by omega,
    ⟨⟨by simp [setDiff, hA.1.1], hcutAB⟩, by rw [cutSize_congr G hdiffAB]; omega⟩,
    ⟨⟨by simp [setDiff, hB.1.1], hcutBA⟩, by rw [cutSize_congr G hdiffBA]; omega⟩,
    by rw [crossEdges_congr G hAB (fun _ => rfl)]; omega,
    by rw [crossEdges_congr G (fun _ => rfl) hAB]; omega⟩

/-- Generalized Corollary 5.1 (all `L : Nat`, even or odd):
Two dangerous extensions `A ⊇ T ∪ TA` and `B ⊇ T ∪ TB` of a maximal tight block `T`
by other maximal tight blocks `TA, TB` must satisfy `(D2)` whenever `A ∪ B` is not dangerous. -/
theorem forces_d2_of_tight_blocks {n m : Nat} (G : Multigraph n m)
    (S : Fin n → Bool) (L : Nat) (w : Fin n) (T TA TB A B : Fin n → Bool)
    (hconn : TermEdgeConnAtLeast G S L)
    (hT : MaxTight G S L w T)
    (hTA_mt : MaxTight G S L w TA)
    (hTB_mt : MaxTight G S L w TB)
    (hTnb : ∃ x : Fin n, IsNeighbor G w x ∧ T x = true)
    (hTAdiff : ∃ x : Fin n, T x = false ∧ TA x = true)
    (hTBdiff : ∃ x : Fin n, T x = false ∧ TB x = true)
    (hA : Dangerous G S L w A) (hB : Dangerous G S L w B)
    (hT_A : setSubset T A) (hTA_A : setSubset TA A)
    (hT_B : setSubset T B) (hTB_B : setSubset TB B)
    (hnotU : ¬ Dangerous G S L w (setUnion A B)) :
    G.cutSize A = L + 1 ∧ G.cutSize B = L + 1 ∧
      Tight G S L w (setDiff A B) ∧ Tight G S L w (setDiff B A) ∧
      G.crossEdges (setInter A B) (setCompl (setUnion A B)) = 1 ∧
      G.crossEdges (singleton w) (setInter A B) = 1 := by
  have ⟨x0, hx0_nb, hx0_T⟩ := hTnb
  cases dangerous_uncross_dichotomy G S L w A B hconn hA hB hnotU
      ⟨x0, hx0_nb, hT_A x0 hx0_T, hT_B x0 hx0_T⟩ with
  | inl hD2 => exact hD2
  | inr hU2 =>
    have hI_tight : Tight G S L w (setInter A B) := hU2.2.2.1
    have hT_I : setSubset T (setInter A B) := fun z hz => by
      simp [setInter, hT_A z hz, hT_B z hz]
    have hI_T : setSubset (setInter A B) T := hT.2 _ hI_tight hT_I
    have hAB : ∀ z : Fin n, setInter A B z = T z := by
      intro z
      cases h1 : setInter A B z <;> cases h2 : T z
      · rfl
      · have h := hT_I z h2; rw [h1] at h; cases h
      · have h := hI_T z h1; rw [h2] at h; cases h
      · rfl
    have ⟨s0, hs0, hTs0⟩ := hT.1.1.2.1
    have ⟨⟨sA, hsA, hTA_sA⟩, _⟩ :=
      (maxTight_diff_isTerminalCut G S L w T TA hconn hT hTA_mt hTAdiff).2
    have ⟨hTAsA, hnotTsA⟩ := Bool.and_eq_true_iff.mp hTA_sA
    have hcutA : IsTerminalCut S (setDiff A T) :=
      ⟨⟨sA, hsA, by simp [setDiff, hTA_A sA hTAsA, hnotTsA]⟩,
       ⟨s0, hs0, by simp [setDiff, hTs0]⟩⟩
    have ⟨⟨sB, hsB, hTB_sB⟩, _⟩ :=
      (maxTight_diff_isTerminalCut G S L w T TB hconn hT hTB_mt hTBdiff).2
    have ⟨hTBsB, hnotTsB⟩ := Bool.and_eq_true_iff.mp hTB_sB
    have hcutB : IsTerminalCut S (setDiff B T) :=
      ⟨⟨sB, hsB, by simp [setDiff, hTB_B sB hTBsB, hnotTsB]⟩,
       ⟨s0, hs0, by simp [setDiff, hTs0]⟩⟩
    have hTw : 1 ≤ G.crossEdges (singleton w) T :=
      crossEdges_singleton_pos_of_neighbor hx0_nb hx0_T
    exact forces_d2_of_u2_terminal_diffs G S L w T A B hconn hT.1 hTw
      hA hB hT_A hT_B hAB hcutA hcutB

/-! ## 2. All-`L` Branch 2 (`R = ∅`) and Main Splitting-Off Theorems -/

/-- Helper: when every dangerous set has `d(w, ·) ≤ 2`, a dangerous set `D` containing two
disjoint-on-`N_w` blocks `T1` (`d(w, T1) = 1`) and `Tb` (`d(w, Tb) ≥ 1`) matches `T1 ∪ Tb` on `N_w`
and has `d(w, D) = 2`. -/
private theorem pin_dangerous_nb_two_blocks {n m : Nat} (G : Multigraph n m)
    {w : Fin n} {T1 Tb D : Fin n → Bool}
    (hT1w : T1 w = false) (hTbw : Tb w = false) (hDw : D w = false)
    (hdisj : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ Tb x = true))
    (hT1_deg1 : G.crossEdges (singleton w) T1 = 1)
    (hTb_pos : 1 ≤ G.crossEdges (singleton w) Tb)
    (hT1_D : setSubset T1 D) (hTb_D : setSubset Tb D)
    (hD_le2 : G.crossEdges (singleton w) D ≤ 2) :
    G.crossEdges (singleton w) D = 2 ∧
    (∀ x : Fin n, IsNeighbor G w x → (D x = true ↔ T1 x = true ∨ Tb x = true)) := by
  have hadd := crossEdges_singleton_add_disj_nb G hT1w hTbw hdisj
  have hle : G.crossEdges (singleton w) (setUnion T1 Tb) ≤ G.crossEdges (singleton w) D :=
    crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
      cases Bool.or_eq_true_iff.mp hz with
      | inl h => exact hT1_D z h
      | inr h => exact hTb_D z h)
  refine ⟨by omega, ?_⟩
  intro x hx_nb
  constructor
  · intro hDx
    cases h1 : T1 x
    · cases hb : Tb x
      · exfalso
        have hlt := crossEdges_singleton_lt_of_nb G (X := setUnion T1 Tb)
          (by simp [setUnion, hT1w, hTbw]) hDw
          (fun z _ hz => by
            cases Bool.or_eq_true_iff.mp hz with
            | inl h => exact hT1_D z h
            | inr h => exact hTb_D z h)
          ⟨x, hx_nb, by simp [setUnion, h1, hb], hDx⟩
        omega
      · right; rfl
    · left; rfl
  · intro h
    cases h with
    | inl h1 => exact hT1_D x h1
    | inr hb => exact hTb_D x hb

/-- Branch 2 (`R = ∅`) contradiction for ALL `L : Nat` (even or odd). -/
theorem splitting_off_branch_R_empty_allL {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hnobridge : NoBridgeAt G w)
    (hdeg : 4 ≤ G.cutSize (singleton w))
    (hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true)
    (hRempty : ∀ x : Fin n, ¬ InR G S L w x) :
    False := by
  have hcov : ∀ x y : Fin n, IsNeighbor G w x → IsNeighbor G w y → x ≠ y →
      ∃ C : Fin n → Bool, Dangerous G S L w C ∧ C x = true ∧ C y = true :=
    fun _ _ hx hy hne => no_admissible_pair_covers_neighbors hno hx hy hne
  have h_all_maxTight : ∀ x : Fin n, IsNeighbor G w x →
      ∃ T : Fin n → Bool, MaxTight G S L w T ∧ T x = true := by
    intro x hx_nb
    have hex : ∃ T : Fin n → Bool, Tight G S L w T ∧ T x = true := by
      apply Classical.byContradiction
      intro hnoT
      exact hRempty x ⟨hx_nb, hnoT⟩
    exact exists_maxTight_of_tight G S L w x hex
  -- Step 1: Choose `A` maximizing `score G w A` among all dangerous sets.
  have ⟨_, ⟨X0, hX0, hX0_deg⟩⟩ := exists_three_neighbors hwS hconn hdeg hno
  have ⟨A, hA, hAmax⟩ := exists_max_of_bounded
    (Dangerous G S L w) (score G w) ((n + 1) * m + n)
    (fun X _ => score_le_bound G w X) ⟨X0, hX0⟩
  have hA_max_deg : ∀ X : Fin n → Bool, Dangerous G S L w X →
      G.crossEdges (singleton w) X ≤ G.crossEdges (singleton w) A :=
    fun X hX => crossEdges_le_of_score_le (hAmax X hX)
  have hA_deg2 : 2 ≤ G.crossEdges (singleton w) A := by
    have := hA_max_deg X0 hX0; omega
  have hA_absorbs_tight : ∀ T : Fin n → Bool, Tight G S L w T →
      (∃ z : Fin n, IsNeighbor G w z ∧ T z = true ∧ A z = true) →
      setSubset T A := by
    intro T hT hsh
    have hU : Dangerous G S L w (setUnion T A) :=
      (tight_dangerous_uncross G S L w T A hconn hT hA hsh).1
    have hsubAU : setSubset A (setUnion T A) := fun z hz => by simp [setUnion, hz]
    have hdegAU : G.crossEdges (singleton w) A ≤ G.crossEdges (singleton w) (setUnion T A) :=
      crossEdges_le_of_subsets G (fun _ h => h) hsubAU
    intro z hTz
    cases hAz : A z
    · exfalso
      have hle := hAmax (setUnion T A) hU
      have hlt := score_lt_of_strict_subset hdegAU hsubAU ⟨z, by simp [setUnion, hTz], hAz⟩
      omega
    · rfl
  -- Step 2: Extract three pairwise disjoint-on-`N_w` maximal tight sets `T1, T2 ⊆ A` and `T3` outside `A`.
  have ⟨v3, hv3_nb, hAv3⟩ := dangerous_exists_outside_neighbor G S L w A hwS hconn hdeg hA
  have ⟨T3, hT3, hT3v3⟩ := h_all_maxTight v3 hv3_nb
  have hT3_disj_A : ∀ x : Fin n, IsNeighbor G w x → ¬ (T3 x = true ∧ A x = true) := by
    intro x hx_nb ⟨hT3x, hAx⟩
    have hsub := hA_absorbs_tight T3 hT3.1 ⟨x, hx_nb, hT3x, hAx⟩
    have := hsub v3 hT3v3
    rw [hAv3] at this; cases this
  have ⟨v1, hv1_nb, hAv1⟩ := exists_neighbor_of_crossEdges_pos G hA.1.1 (by omega : 1 ≤ G.crossEdges (singleton w) A)
  have ⟨T1, hT1, hT1v1⟩ := h_all_maxTight v1 hv1_nb
  have hT1_A : setSubset T1 A := hA_absorbs_tight T1 hT1.1 ⟨v1, hv1_nb, hT1v1, hAv1⟩
  have hT1_disj_T3 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ T3 x = true) :=
    fun x hx ⟨h1, h3⟩ => hT3_disj_A x hx ⟨h3, hT1_A x h1⟩
  have ⟨v2, hv2_nb, hAv2, hT1v2⟩ : ∃ v2 : Fin n, IsNeighbor G w v2 ∧ A v2 = true ∧ T1 v2 = false := by
    apply Classical.byContradiction
    intro hno2
    have hA_eq_T1 : G.crossEdges (singleton w) A = G.crossEdges (singleton w) T1 := by
      apply crossEdges_singleton_eq_of_nb G hA.1.1 hT1.1.1.1
      intro x hx_nb
      constructor
      · intro hAx
        cases h1 : T1 x
        · exact absurd ⟨x, hx_nb, hAx, h1⟩ hno2
        · rfl
      · exact hT1_A x
    have hv13 : v1 ≠ v3 := fun h => by rw [h, hAv3] at hAv1; cases hAv1
    have ⟨D, hD, hT1_D, hT3_D⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT3.1 hv1_nb hT1v1 hv3_nb hT3v3 hv13
    have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT3.1.1.1 hT1_disj_T3
    have hle1 : G.crossEdges (singleton w) (setUnion T1 T3) ≤ G.crossEdges (singleton w) D :=
      crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by
        cases Bool.or_eq_true_iff.mp hz with
        | inl h => exact hT1_D z h
        | inr h => exact hT3_D z h)
    have hle2 := hA_max_deg D hD
    have hT3_pos : 1 ≤ G.crossEdges (singleton w) T3 :=
      crossEdges_singleton_pos_of_neighbor hv3_nb hT3v3
    omega
  have ⟨T2, hT2, hT2v2⟩ := h_all_maxTight v2 hv2_nb
  have hT2_A : setSubset T2 A := hA_absorbs_tight T2 hT2.1 ⟨v2, hv2_nb, hT2v2, hAv2⟩
  have hT1_disj_T2 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ T2 x = true) := by
    intro x hx_nb ⟨h1, h2⟩
    have hsub := maxTight_absorbs_tight G S L w T1 T2 hconn hT1 hT2.1 ⟨x, hx_nb, h1, h2⟩
    have := hsub v2 hT2v2
    rw [hT1v2] at this; cases this
  have hT2_disj_T3 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T2 x = true ∧ T3 x = true) :=
    fun x hx ⟨h2, h3⟩ => hT3_disj_A x hx ⟨h3, hT2_A x h2⟩
  have hv12 : v1 ≠ v2 := fun h => by rw [h, hT1v2] at hT1v1; cases hT1v1
  have hv13 : v1 ≠ v3 := fun h => by rw [h, hAv3] at hAv1; cases hAv1
  have hv23 : v2 ≠ v3 := fun h => by rw [h, hAv3] at hAv2; cases hAv2
  -- Step 3: Split on whether `T1, T2, T3` cover `N_w`.
  cases Classical.em (∃ v4 : Fin n, IsNeighbor G w v4 ∧
      T1 v4 = false ∧ T2 v4 = false ∧ T3 v4 = false) with
  | inr hcover =>
    -- Subcase 2a: 3-block arithmetic kill on `T1, T2, T3`.
    have ⟨D12, hD12, h12_1, h12_2⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT2.1 hv1_nb hT1v1 hv2_nb hT2v2 hv12
    have ⟨D13, hD13, h13_1, h13_3⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT3.1 hv1_nb hT1v1 hv3_nb hT3v3 hv13
    have ⟨D23, hD23, h23_2, h23_3⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT2.1 hT3.1 hv2_nb hT2v2 hv3_nb hT3v3 hv23
    exact three_block_cover_absurd G S L w T1 T2 T3 hwS hconn hdeg
      hT1.1.1.1 hT2.1.1.1 hT3.1.1.1
      hT1_disj_T2 hT1_disj_T3 hT2_disj_T3
      (fun x hx_nb => by
        cases h1 : T1 x
        · cases h2 : T2 x
          · cases h3 : T3 x
            · exact absurd ⟨x, hx_nb, h1, h2, h3⟩ hcover
            · right; right; rfl
          · right; left; rfl
        · left; rfl)
      ⟨D12, hD12, fun x _ h => h12_1 x h, fun x _ h => h12_2 x h⟩
      ⟨D13, hD13, fun x _ h => h13_1 x h, fun x _ h => h13_3 x h⟩
      ⟨D23, hD23, fun x _ h => h23_2 x h, fun x _ h => h23_3 x h⟩
  | inl hv4_ex =>
    -- Subcase 2b: Fourth block `T4` → `forces_d2_of_tight_blocks` (all `L`!) forces `d(w, A) = 2`
    -- and 3-set `(D2)` collapse via `three_set_d2_collapse`.
    have ⟨v4, hv4_nb, hT1v4, hT2v4, hT3v4⟩ := hv4_ex
    have ⟨T4, hT4, hT4v4⟩ := h_all_maxTight v4 hv4_nb
    have hT1_disj_T4 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T1 x = true ∧ T4 x = true) := by
      intro x hx_nb ⟨h1, h4⟩
      have hsub := maxTight_absorbs_tight G S L w T1 T4 hconn hT1 hT4.1 ⟨x, hx_nb, h1, h4⟩
      have := hsub v4 hT4v4
      rw [hT1v4] at this; cases this
    have hT2_disj_T4 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T2 x = true ∧ T4 x = true) := by
      intro x hx_nb ⟨h2, h4⟩
      have hsub := maxTight_absorbs_tight G S L w T2 T4 hconn hT2 hT4.1 ⟨x, hx_nb, h2, h4⟩
      have := hsub v4 hT4v4
      rw [hT2v4] at this; cases this
    have hT3_disj_T4 : ∀ x : Fin n, IsNeighbor G w x → ¬ (T3 x = true ∧ T4 x = true) := by
      intro x hx_nb ⟨h3, h4⟩
      have hsub := maxTight_absorbs_tight G S L w T3 T4 hconn hT3 hT4.1 ⟨x, hx_nb, h3, h4⟩
      have := hsub v4 hT4v4
      rw [hT3v4] at this; cases this
    have hT1v3 : T1 v3 = false := by
      cases h : T1 v3
      · rfl
      · exact absurd ⟨h, hT3v3⟩ (hT1_disj_T3 v3 hv3_nb)
    have hT2v1 : T2 v1 = false := by
      cases h : T2 v1
      · rfl
      · exact absurd ⟨hT1v1, h⟩ (hT1_disj_T2 v1 hv1_nb)
    have hT2v3 : T2 v3 = false := by
      cases h : T2 v3
      · rfl
      · exact absurd ⟨h, hT3v3⟩ (hT2_disj_T3 v3 hv3_nb)
    have hT3v1 : T3 v1 = false := by
      cases h : T3 v1
      · rfl
      · exact absurd ⟨hT1v1, h⟩ (hT1_disj_T3 v1 hv1_nb)
    have hT3v2 : T3 v2 = false := by
      cases h : T3 v2
      · rfl
      · exact absurd ⟨hT2v2, h⟩ (hT2_disj_T3 v2 hv2_nb)
    have hT4v1 : T4 v1 = false := by
      cases h : T4 v1
      · rfl
      · exact absurd ⟨hT1v1, h⟩ (hT1_disj_T4 v1 hv1_nb)
    have hT4v2 : T4 v2 = false := by
      cases h : T4 v2
      · rfl
      · exact absurd ⟨hT2v2, h⟩ (hT2_disj_T4 v2 hv2_nb)
    have hT4v3 : T4 v3 = false := by
      cases h : T4 v3
      · rfl
      · exact absurd ⟨hT3v3, h⟩ (hT3_disj_T4 v3 hv3_nb)
    have hv14 : v1 ≠ v4 := fun h => by rw [h, hT1v4] at hT1v1; cases hT1v1
    have ⟨B1, hB1, hT1_B1, hT3_B1⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT3.1 hv1_nb hT1v1 hv3_nb hT3v3 hv13
    have ⟨B2, hB2, hT2_B2, hT3_B2⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT2.1 hT3.1 hv2_nb hT2v2 hv3_nb hT3v3 hv23
    -- Compare `(A, B1)` using `forces_d2_of_tight_blocks`.
    have hnotAB1 : ¬ Dangerous G S L w (setUnion A B1) := by
      intro hU
      have hle := hA_max_deg _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v3, hv3_nb, hAv3, by simp [setUnion, hT3_B1 v3 hT3v3]⟩
      omega
    have hD2_AB1 := forces_d2_of_tight_blocks G S L w T1 T2 T3 A B1 hconn
      hT1 hT2 hT3 ⟨v1, hv1_nb, hT1v1⟩ ⟨v2, hT1v2, hT2v2⟩ ⟨v3, hT1v3, hT3v3⟩
      hA hB1 hT1_A hT2_A hT1_B1 hT3_B1 hnotAB1
    have ⟨hdA, hdB1, htAB1, htB1A, hcAB1, hdw_I1⟩ := hD2_AB1
    have hT1_deg1 : G.crossEdges (singleton w) T1 = 1 := by
      have hpos := crossEdges_singleton_pos_of_neighbor hv1_nb hT1v1
      have hle : G.crossEdges (singleton w) T1 ≤ G.crossEdges (singleton w) (setInter A B1) :=
        crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by simp [setInter, hT1_A z hz, hT1_B1 z hz])
      omega
    have hI1_iff : ∀ x : Fin n, IsNeighbor G w x → (setInter A B1 x = true ↔ T1 x = true) := by
      intro x hx_nb
      constructor
      · intro hIx
        cases h1 : T1 x
        · exfalso
          have hlt := crossEdges_singleton_lt_of_nb G hT1.1.1.1 (by simp [setInter, hA.1.1])
            (fun z _ hz => by simp [setInter, hT1_A z hz, hT1_B1 z hz])
            ⟨x, hx_nb, h1, hIx⟩
          omega
        · rfl
      · intro h1; simp [setInter, hT1_A x h1, hT1_B1 x h1]
    have hB1v2 : B1 v2 = false := by
      cases h : B1 v2
      · rfl
      · have h1 := (hI1_iff v2 hv2_nb).mp (by simp [setInter, hAv2, h])
        rw [hT1v2] at h1; cases h1
    have hAB1_sub_T2 : setSubset (setDiff A B1) T2 :=
      maxTight_absorbs_tight G S L w T2 (setDiff A B1) hconn hT2 htAB1
        ⟨v2, hv2_nb, hT2v2, by simp [setDiff, hAv2, hB1v2]⟩
    have hA_iff : ∀ x : Fin n, IsNeighbor G w x → (A x = true ↔ T1 x = true ∨ T2 x = true) := by
      intro x hx_nb
      constructor
      · intro hAx
        cases hBx : B1 x
        · right; exact hAB1_sub_T2 x (by simp [setDiff, hAx, hBx])
        · left; exact (hI1_iff x hx_nb).mp (by simp [setInter, hAx, hBx])
      · intro h
        cases h with
        | inl h1 => exact hT1_A x h1
        | inr h2 => exact hT2_A x h2
    -- Compare `(A, B2)` using `forces_d2_of_tight_blocks` to get `d(w, T2) = 1`.
    have hnotAB2 : ¬ Dangerous G S L w (setUnion A B2) := by
      intro hU
      have hle := hA_max_deg _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v3, hv3_nb, hAv3, by simp [setUnion, hT3_B2 v3 hT3v3]⟩
      omega
    have hD2_AB2 := forces_d2_of_tight_blocks G S L w T2 T1 T3 A B2 hconn
      hT2 hT1 hT3 ⟨v2, hv2_nb, hT2v2⟩ ⟨v1, hT2v1, hT1v1⟩ ⟨v3, hT2v3, hT3v3⟩
      hA hB2 hT2_A hT1_A hT2_B2 hT3_B2 hnotAB2
    have hdw_I2 := hD2_AB2.2.2.2.2.2
    have hT2_deg1 : G.crossEdges (singleton w) T2 = 1 := by
      have hpos := crossEdges_singleton_pos_of_neighbor hv2_nb hT2v2
      have hle : G.crossEdges (singleton w) T2 ≤ G.crossEdges (singleton w) (setInter A B2) :=
        crossEdges_le_of_subsets G (fun _ h => h) (fun z hz => by simp [setInter, hT2_A z hz, hT2_B2 z hz])
      omega
    -- Hence `d(w, A) = 2`, so EVERY dangerous set has `d(w, X) ≤ 2`!
    have hA_deg_eq2 : G.crossEdges (singleton w) A = 2 := by
      have heq := crossEdges_singleton_eq_of_nb G (Y := setUnion T1 T2)
        hA.1.1 (by simp [setUnion, hT1.1.1.1, hT2.1.1.1])
        (fun x hx_nb => by
          rw [hA_iff x hx_nb]
          unfold setUnion
          exact Bool.or_eq_true_iff.symm)
      have hadd := crossEdges_singleton_add_disj_nb G hT1.1.1.1 hT2.1.1.1 hT1_disj_T2
      omega
    have hall_le2 : ∀ X : Fin n → Bool, Dangerous G S L w X →
        G.crossEdges (singleton w) X ≤ 2 := by
      intro X hX; have := hA_max_deg X hX; omega
    -- Form `X3` covering `T1 ∪ T4`, pin down `B1` and `X3` on `N_w`, and apply `three_set_d2_collapse`.
    have ⟨X3, hX3, hT1_X3, hT4_X3⟩ :=
      exists_dangerous_cover_two_tight hconn hcov hT1.1 hT4.1 hv1_nb hT1v1 hv4_nb hT4v4 hv14
    have hAv4 : A v4 = false := by
      cases h : A v4
      · rfl
      · cases (hA_iff v4 hv4_nb).mp h with
        | inl h1 => rw [hT1v4] at h1; cases h1
        | inr h2 => rw [hT2v4] at h2; cases h2
    have ⟨hB1_deg2, hB1_iff⟩ := pin_dangerous_nb_two_blocks G
      hT1.1.1.1 hT3.1.1.1 hB1.1.1 hT1_disj_T3 hT1_deg1
      (crossEdges_singleton_pos_of_neighbor hv3_nb hT3v3)
      hT1_B1 hT3_B1 (hall_le2 B1 hB1)
    have ⟨_, hX3_iff⟩ := pin_dangerous_nb_two_blocks G
      hT1.1.1.1 hT4.1.1.1 hX3.1.1 hT1_disj_T4 hT1_deg1
      (crossEdges_singleton_pos_of_neighbor hv4_nb hT4v4)
      hT1_X3 hT4_X3 (hall_le2 X3 hX3)
    have hB1v4 : B1 v4 = false := by
      cases h : B1 v4
      · rfl
      · cases (hB1_iff v4 hv4_nb).mp h with
        | inl h1 => rw [hT1v4] at h1; cases h1
        | inr h3 => rw [hT3v4] at h3; cases h3
    have hX3v2 : X3 v2 = false := by
      cases h : X3 v2
      · rfl
      · cases (hX3_iff v2 hv2_nb).mp h with
        | inl h1 => rw [hT1v2] at h1; cases h1
        | inr h4 => rw [hT4v2] at h4; cases h4
    have hX3v3 : X3 v3 = false := by
      cases h : X3 v3
      · rfl
      · cases (hX3_iff v3 hv3_nb).mp h with
        | inl h1 => rw [hT1v3] at h1; cases h1
        | inr h4 => rw [hT4v3] at h4; cases h4
    have hnotAX3 : ¬ Dangerous G S L w (setUnion A X3) := by
      intro hU
      have hle := hall_le2 _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hA.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v4, hv4_nb, hAv4, by simp [setUnion, hT4_X3 v4 hT4v4]⟩
      omega
    have hD2_AX3 := forces_d2_of_tight_blocks G S L w T1 T2 T4 A X3 hconn
      hT1 hT2 hT4 ⟨v1, hv1_nb, hT1v1⟩ ⟨v2, hT1v2, hT2v2⟩ ⟨v4, hT1v4, hT4v4⟩
      hA hX3 hT1_A hT2_A hT1_X3 hT4_X3 hnotAX3
    have ⟨_, hdX3, htAX3, htX3A, hcAX3, _⟩ := hD2_AX3
    have hnotB1X3 : ¬ Dangerous G S L w (setUnion B1 X3) := by
      intro hU
      have hle := hall_le2 _ hU
      have hlt := crossEdges_singleton_lt_of_nb G hB1.1.1 hU.1.1
        (fun z _ hz => by simp [setUnion, hz])
        ⟨v4, hv4_nb, hB1v4, by simp [setUnion, hT4_X3 v4 hT4v4]⟩
      omega
    have hD2_B1X3 := forces_d2_of_tight_blocks G S L w T1 T3 T4 B1 X3 hconn
      hT1 hT3 hT4 ⟨v1, hv1_nb, hT1v1⟩ ⟨v3, hT1v3, hT3v3⟩ ⟨v4, hT1v4, hT4v4⟩
      hB1 hX3 hT1_B1 hT3_B1 hT1_X3 hT4_X3 hnotB1X3
    have ⟨_, _, htB1X3, htX3B1, hcB1X3, _⟩ := hD2_B1X3
    have hbridge := three_set_d2_collapse G S L w A B1 X3 hconn
      hA.1.1 hB1.1.1 hX3.1.1 hdA hdB1 hdX3
      htAB1 htB1A htAX3 htX3A htB1X3 htX3B1
      hcAB1 hcAX3 hcB1X3
      ⟨v1, hv1_nb, hAv1, hT1_B1 v1 hT1v1, hT1_X3 v1 hT1v1⟩
      ⟨v2, hv2_nb, hAv2, hB1v2, hX3v2⟩
      ⟨v3, hv3_nb, hAv3, hT3_B1 v3 hT3v3, hX3v3⟩
      ⟨v4, hv4_nb, hAv4, hB1v4, hT4_X3 v4 hT4v4⟩
    exact hnobridge (setInter A (setInter B1 X3))
      ⟨v1, by simp [setInter, hAv1, hT1_B1 v1 hT1v1, hT1_X3 v1 hT1v1]⟩
      (by simp [setInter, hA.1.1])
      hbridge

/-- Pure combinatorial Terminal-Cut Splitting-Off Theorem for ANY `L : Nat` (even or odd). -/
theorem terminal_splitting_off_pair_allL {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hnobridge : NoBridgeAt G w)
    (hdeg : 4 ≤ G.cutSize (singleton w)) :
    ∃ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 ∧
      G.isLink e1 w x ∧
      G.isLink e2 w y ∧
      x ≠ w ∧ y ≠ w ∧
      ¬ ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true := by
  apply Classical.byContradiction
  intro hno_pair
  have hno : ∀ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 → G.isLink e1 w x → G.isLink e2 w y → x ≠ w → y ≠ w →
      ∃ X : Fin n → Bool, Dangerous G S L w X ∧ X x = true ∧ X y = true := by
    intro e1 e2 x y hne hl1 hl2 hxw hyw
    apply Classical.byContradiction
    intro hnodang
    exact hno_pair ⟨e1, e2, x, y, hne, hl1, hl2, hxw, hyw, hnodang⟩
  cases Classical.em (∃ u0 : Fin n, InR G S L w u0) with
  | inl hRne =>
    exact splitting_off_branch_R_nonempty G S L w hwS hconn hnobridge hdeg hno hRne
  | inr hRempty =>
    exact splitting_off_branch_R_empty_allL G S L w hwS hconn hnobridge hdeg hno
      (fun x hx => hRempty ⟨x, hx⟩)

/-- GraphOps-integrated Terminal-Cut Splitting-Off Theorem for ANY `L ≥ 2` (even or odd):
for any loopless edge-critical `L`-terminal-edge-connected multigraph `G` and Steiner vertex `w`
of cut-degree `≥ 4`, there is an admissible pair `(e1, e2)` preserving `TermEdgeConnAtLeast · S L`
either via `splitOffSame` (parallel edges to the same neighbor) or `splitOffDiff` (distinct neighbors). -/
theorem terminal_splitting_off_graphOps_allL {n m : Nat}
    (G : Multigraph n m) (S : Fin n → Bool) (L : Nat) (w : Fin n)
    (hL : 2 ≤ L)
    (hloopless : ∀ e : Fin m, G.isLoop e = false)
    (hwS : S w = false)
    (hconn : TermEdgeConnAtLeast G S L)
    (hcrit : EdgeCritical G S L)
    (hdeg : 4 ≤ cutDeg G w) :
    (∃ (e1 e2 : Fin m) (x : Fin n),
      e1 ≠ e2 ∧ G.isLink e1 w x ∧ G.isLink e2 w x ∧
      TermEdgeConnAtLeast (splitOffSame G e1 e2) S L)
    ∨
    (∃ (e1 e2 : Fin m) (x y : Fin n),
      e1 ≠ e2 ∧ x ≠ y ∧ G.isLink e1 w x ∧ G.isLink e2 w y ∧
      TermEdgeConnAtLeast (splitOffDiff G e1 e2 x y) S L) := by
  have _ := hloopless
  have hnobridge : NoBridgeAt G w :=
    noBridgeAt_of_edgeCritical G S L w hL hconn hcrit
  have ⟨e1, e2, x, y, hne, hl1, hl2, _, _, hnodang⟩ :=
    terminal_splitting_off_pair_allL G S L w hwS hconn hnobridge hdeg
  by_cases hxy : x = y
  · subst hxy
    left
    refine ⟨e1, e2, x, hne, hl1, hl2, ?_⟩
    apply termEdgeConn_of_false_at w
    intro X ⟨hXw, hXcut⟩
    have hcs := splitOffSame_cutSize G hne hl1 hl2 X hXw
    have hge : L ≤ G.cutSize X := hconn X hXcut
    cases hXx : X x
    · rw [hXx] at hcs; simp at hcs; omega
    · rw [hXx] at hcs; simp at hcs
      have hL2 : L + 2 ≤ G.cutSize X := by
        apply Classical.byContradiction
        intro hlt
        exact hnodang ⟨X, ⟨⟨hXw, hXcut⟩, by omega⟩, hXx, hXx⟩
      omega
  · right
    refine ⟨e1, e2, x, y, hne, hxy, hl1, hl2, ?_⟩
    apply termEdgeConn_of_false_at w
    intro X ⟨hXw, hXcut⟩
    have hcs := splitOffDiff_cutSize G hne hl1 hl2 X hXw
    have hge : L ≤ G.cutSize X := hconn X hXcut
    cases hXx : X x <;> cases hXy : X y
    · rw [hXx, hXy] at hcs; simp at hcs; omega
    · rw [hXx, hXy] at hcs; simp at hcs; omega
    · rw [hXx, hXy] at hcs; simp at hcs; omega
    · rw [hXx, hXy] at hcs; simp at hcs
      have hL2 : L + 2 ≤ G.cutSize X := by
        apply Classical.byContradiction
        intro hlt
        exact hnodang ⟨X, ⟨⟨hXw, hXcut⟩, by omega⟩, hXx, hXy⟩
      omega

end Kriesell
