/-
  Kriesell/ClaimB.lean  (Draft: work/WS4_ClaimB_Proto.lean)
  Self-contained pure Lean 4.37.0 proof of:
  1. Lemma 3.3 (`root_atom_solver`, all `k ≥ 3`, `L ≥ 4 * k`) — shared with Claim C.
  2. Shared child-atom definitions, `(TC)`, `(⋆_0)`, Lemma 3.5 (`(⋆)` and `(⋆⋆)`),
     Lemma 3.6 (`standard_union_full_rank`), `dropMatroidUnion`, crossing inequality `(‡)`,
     polymatroid deficit/base extension, and Lemma 3.7 (`childAtomSolution_of_dropBase`)
     — all exported cleanly for `Kriesell.ClaimC`.
  3. Section 4 + `simplified_proof_v1.md` cleanups (`child_atom_solver_B`, all `k ≥ 3`,
     all odd `L ≥ 5 * k`).
  4. Top-level `theorem claimB : KriesellPilot.ClaimB_Stmt`.

  Dependencies: `Kriesell.AtomGluing`, `Kriesell.GenHyperPacking`, `Kriesell.IterativeRounding`
  (zero Mathlib, zero external packages, zero `sorry`, zero custom axioms, zero `native_decide`).
-/

import Kriesell.AtomGluing
import Kriesell.GenHyperPacking
import Kriesell.IterativeRounding

namespace Kriesell

open KriesellPilot

/-! ## 1. Elementary `Nat`/`Q` Sum, Partition-Hit, and Tree-Assignment Helpers -/

theorem foldr_add_eq_listSum {α : Type u} (l : List α) (f : α → Nat) :
    l.foldr (fun x acc => f x + acc) 0 = listSum l f := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.foldr, listSum, ih]

theorem sumFin_eq_listSum {n : Nat} (f : Fin n → Nat) :
    sumFin n f = listSum (List.finRange n) f :=
  foldr_add_eq_listSum (List.finRange n) f

theorem listSum_congr_pub {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → listSum l f = listSum l g
  | [], _ => rfl
  | a :: t, h => by
    simp only [listSum]
    rw [h a (List.Mem.head _), listSum_congr_pub t (fun b hb => h b (List.Mem.tail _ hb))]

theorem listSum_add_pub {α : Type u} (f g : α → Nat) :
    ∀ l : List α, listSum l (fun a => f a + g a) = listSum l f + listSum l g
  | [] => rfl
  | a :: t => by
    have ih := listSum_add_pub f g t
    simp only [listSum]; omega

theorem listSum_le_pub {α : Type u} {f g : α → Nat} :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → listSum l f ≤ listSum l g
  | [], _ => Nat.le_refl 0
  | a :: t, h => by
    have ha := h a (List.Mem.head _)
    have ht := listSum_le_pub t (fun b hb => h b (List.Mem.tail _ hb))
    simp only [listSum]; omega

theorem listSum_mul_left_pub {α : Type u} (c : Nat) (f : α → Nat) :
    ∀ l : List α, listSum l (fun a => c * f a) = c * listSum l f
  | [] => by simp [listSum]
  | a :: t => by
    have ih := listSum_mul_left_pub c f t
    simp only [listSum]; rw [ih, Nat.mul_add]

theorem listSum_zero_pub {α : Type u} :
    ∀ l : List α, listSum l (fun _ => 0) = 0
  | [] => rfl
  | _ :: t => by simp [listSum, listSum_zero_pub t]

theorem listSum_b2n_pub {α : Type u} (p : α → Bool) :
    ∀ l : List α, listSum l (fun a => b2n (p a)) = l.countP p
  | [] => rfl
  | a :: t => by
    rw [countP_cons_b2n]; simp only [listSum, listSum_b2n_pub p t]

theorem listSum_const_pub {α : Type u} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [listSum]
  | cons _ t ih => simp only [listSum, List.length_cons, ih, Nat.mul_succ]; omega

theorem listSum_ite_const_pub {α : Type u} (l : List α) (p : α → Bool) (c : Nat) :
    listSum l (fun a => if p a then c else 0) = c * l.countP p := by
  induction l with
  | nil => simp [listSum]
  | cons a t ih =>
    simp only [listSum, ih, countP_cons_b2n]
    unfold b2n
    cases p a <;> simp [Nat.mul_add] <;> omega

theorem listSum_swap_pub {α : Type u} {β : Type v} (la : List α) (lb : List β)
    (f : α → β → Nat) :
    listSum la (fun a => listSum lb (fun b => f a b)) =
    listSum lb (fun b => listSum la (fun a => f a b)) := by
  induction la with
  | nil => simp [listSum, listSum_zero_pub]
  | cons a t ih =>
    simp only [listSum, ih, ← listSum_add_pub]

theorem listSum_single_pub {α : Type u} [BEq α] [LawfulBEq α]
    {l : List α} (hnd : NoDup l) {a : α} (ha : a ∈ l) (f : α → Nat) :
    listSum l (fun x => if x == a then f x else 0) = f a := by
  induction l with
  | nil => cases ha
  | cons b t ih =>
    cases hnd with
    | cons hnot hnd' =>
      simp only [listSum]
      cases ha with
      | head =>
        simp only [beq_self_eq_true, ↓reduceIte]
        have hz : listSum t (fun x => if x == a then f x else 0) = 0 := by
          refine Eq.trans (listSum_congr_pub (g := fun _ => 0) t ?_) (listSum_zero_pub t)
          intro x hx
          have hne : (x == a) = false := by
            cases hxa : (x == a)
            · rfl
            · exact absurd (beq_iff_eq.mp hxa ▸ hx) hnot
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hz]; omega
      | tail _ ha' =>
        have hne : (b == a) = false := by
          cases hba : (b == a)
          · rfl
          · exact absurd ((beq_iff_eq.mp hba).symm ▸ ha') hnot
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hnd' ha'

theorem sumFin_congr_pub {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  rw [sumFin_eq_listSum, sumFin_eq_listSum]
  exact listSum_congr_pub _ (fun i _ => h i)

theorem sumFin_add_pub {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  rw [sumFin_eq_listSum, sumFin_eq_listSum, sumFin_eq_listSum]
  exact listSum_add_pub f g _

theorem sumFin_le_pub {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  rw [sumFin_eq_listSum, sumFin_eq_listSum]
  exact listSum_le_pub _ (fun i _ => h i)

theorem sumFin_const_pub (n c : Nat) : sumFin n (fun _ => c) = c * n := by
  rw [sumFin_eq_listSum, listSum_const_pub, length_finRange]

theorem sumFin_single_pub {n : Nat} (v : Fin n) (f : Fin n → Nat) :
    sumFin n (fun x => if x == v then f x else 0) = f v := by
  rw [sumFin_eq_listSum]
  exact listSum_single_pub (noDup_finRange n) (mem_finRange v) f

theorem sumFin_b2n_pub {n : Nat} (p : Fin n → Bool) :
    sumFin n (fun i => b2n (p i)) = (List.finRange n).countP p := by
  rw [sumFin_eq_listSum]
  exact listSum_b2n_pub p _

theorem sumFin_le_of_mem_pub {n : Nat} (f : Fin n → Nat) (v : Fin n) :
    f v ≤ sumFin n f := by
  rw [← sumFin_single_pub v f]
  apply sumFin_le_pub
  intro x
  cases (x == v) <;> simp

theorem sumFin_add_two_le_pub {n : Nat} (f : Fin n → Nat) {v1 v2 : Fin n} (hne : v1 ≠ v2) :
    f v1 + f v2 ≤ sumFin n f := by
  have h1 : f v1 + f v2 = sumFin n (fun x => (if x == v1 then f x else 0) + (if x == v2 then f x else 0)) := by
    rw [sumFin_add_pub, sumFin_single_pub, sumFin_single_pub]
  rw [h1]
  apply sumFin_le_pub
  intro x
  cases h1x : (x == v1)
  · cases (x == v2) <;> simp
  · have hx1 : x = v1 := beq_iff_eq.mp h1x
    have h2x : (x == v2) = false := by
      cases h : (x == v2)
      · rfl
      · exact absurd (hx1.symm.trans (beq_iff_eq.mp h)) hne
    rw [h2x]; simp

theorem sumSet_b2n_eq_countP {m : Nat} (A p : Fin m → Bool) :
    sumSet A (fun e => b2n (p e)) = (List.finRange m).countP (fun e => A e && p e) := by
  unfold sumSet
  rw [← sumFin_b2n_pub]
  apply sumFin_congr_pub
  intro e
  dsimp only
  cases A e <;> cases p e <;> rfl

theorem sumSet_const_one {m : Nat} (A : Fin m → Bool) :
    sumSet A (fun _ => 1) = setCard A := by
  unfold sumSet setCard
  rw [sumFin_eq_listSum, listSum_ite_const_pub, Nat.one_mul]

theorem setCard_setEmpty (m : Nat) : setCard (setEmpty (m := m)) = 0 :=
  setCard_empty m

private theorem list_any_false {α : Type u} : ∀ l : List α, l.any (fun _ => false) = false
  | [] => rfl
  | _ :: t => list_any_false t

def natMax (a b : Nat) : Nat := if a ≤ b then b else a
def natMin (a b : Nat) : Nat := if a ≤ b then a else b

theorem le_natMax_left (a b : Nat) : a ≤ natMax a b := by unfold natMax; split <;> omega
theorem le_natMax_right (a b : Nat) : b ≤ natMax a b := by unfold natMax; split <;> omega
theorem natMax_eq_right {a b : Nat} (h : a ≤ b) : natMax a b = b := by unfold natMax; split <;> omega
theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by unfold natMin; split <;> omega
theorem natMin_le_right (a b : Nat) : natMin a b ≤ b := by unfold natMin; split <;> omega

/-! ### `Q` Summation Helpers -/

theorem sumFinQ_congr_pub {m : Nat} {f g : Fin m → Q} (h : ∀ i, f i = g i) :
    sumFinQ m f = sumFinQ m g := by
  have haux : ∀ l : List (Fin m), l.foldr (fun i acc => f i + acc) 0 =
      l.foldr (fun i acc => g i + acc) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.foldr, h a, ih]
  exact haux (List.finRange m)

theorem sumFinQ_add_pub {m : Nat} (f g : Fin m → Q) :
    sumFinQ m (fun i => f i + g i) = sumFinQ m f + sumFinQ m g := by
  have haux : ∀ l : List (Fin m),
      l.foldr (fun i acc => (f i + g i) + acc) 0 =
      l.foldr (fun i acc => f i + acc) 0 + l.foldr (fun i acc => g i + acc) 0 := by
    intro l
    induction l with
    | nil => exact (Q.add_zero 0).symm
    | cons a t ih =>
      simp only [List.foldr, ih]
      calc (f a + g a) + (t.foldr (fun i acc => f i + acc) 0 + t.foldr (fun i acc => g i + acc) 0)
          = f a + (g a + (t.foldr (fun i acc => f i + acc) 0 + t.foldr (fun i acc => g i + acc) 0)) :=
            Q.add_assoc _ _ _
        _ = f a + ((g a + t.foldr (fun i acc => f i + acc) 0) + t.foldr (fun i acc => g i + acc) 0) := by
            rw [← Q.add_assoc (g a)]
        _ = f a + ((t.foldr (fun i acc => f i + acc) 0 + g a) + t.foldr (fun i acc => g i + acc) 0) := by
            rw [Q.add_comm (g a)]
        _ = f a + (t.foldr (fun i acc => f i + acc) 0 + (g a + t.foldr (fun i acc => g i + acc) 0)) := by
            rw [Q.add_assoc]
        _ = (f a + t.foldr (fun i acc => f i + acc) 0) + (g a + t.foldr (fun i acc => g i + acc) 0) :=
            (Q.add_assoc _ _ _).symm
  exact haux (List.finRange m)

theorem sumFinQ_mul_left_pub {m : Nat} (c : Q) (f : Fin m → Q) :
    sumFinQ m (fun i => c * f i) = c * sumFinQ m f := by
  have haux : ∀ l : List (Fin m),
      l.foldr (fun i acc => c * f i + acc) 0 = c * l.foldr (fun i acc => f i + acc) 0 := by
    intro l
    induction l with
    | nil => exact (Q.mul_zero c).symm
    | cons a t ih => simp only [List.foldr, ih, Q.left_distrib]
  exact haux (List.finRange m)

theorem sumFinQ_mul_right_pub {m : Nat} (f : Fin m → Q) (c : Q) :
    sumFinQ m (fun i => f i * c) = sumFinQ m f * c := by
  have hcongr : sumFinQ m (fun i => f i * c) = sumFinQ m (fun i => c * f i) :=
    sumFinQ_congr_pub (fun i => Q.mul_comm _ _)
  rw [hcongr, sumFinQ_mul_left_pub, Q.mul_comm]

theorem sumFinQ_le_pub {m : Nat} {f g : Fin m → Q} (h : ∀ i, f i ≤ g i) :
    sumFinQ m f ≤ sumFinQ m g := by
  have haux : ∀ l : List (Fin m),
      l.foldr (fun i acc => f i + acc) 0 ≤ l.foldr (fun i acc => g i + acc) 0 := by
    intro l
    induction l with
    | nil => exact Q.le_refl 0
    | cons a t ih => simp only [List.foldr]; exact Q.add_le_add (h a) ih
  exact haux (List.finRange m)

theorem sumFinQ_ofNat_pub {m : Nat} (f : Fin m → Nat) :
    sumFinQ m (fun i => Q.ofNat (f i)) = Q.ofNat (sumFin m f) := by
  have haux : ∀ l : List (Fin m),
      l.foldr (fun i acc => Q.ofNat (f i) + acc) 0 =
      Q.ofNat (l.foldr (fun i acc => f i + acc) 0) := by
    intro l
    induction l with
    | nil => exact Q.ofNat_zero.symm
    | cons a t ih => simp only [List.foldr, ih, Q.ofNat_add]
  exact haux (List.finRange m)

theorem sumFinQ_sub_pub {m : Nat} (f g : Fin m → Q) :
    sumFinQ m (fun i => f i - g i) + sumFinQ m g = sumFinQ m f := by
  rw [← sumFinQ_add_pub]
  apply sumFinQ_congr_pub
  intro i
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]

theorem sumSubsetQ_le_sumFinQ {m : Nat} {y : Fin m → Q} (hy : ∀ e, (0 : Q) ≤ y e)
    (A : Fin m → Bool) : sumSubsetQ y A ≤ sumFinQ m y := by
  unfold sumSubsetQ
  apply sumFinQ_le_pub
  intro e
  cases A e
  · exact hy e
  · exact Q.le_refl _

theorem sumSubsetQ_congr_pred {m : Nat} (y : Fin m → Q) {A B : Fin m → Bool}
    (h : ∀ e, A e = B e) : sumSubsetQ y A = sumSubsetQ y B := by
  unfold sumSubsetQ
  exact sumFinQ_congr_pub (fun e => by rw [h e])

theorem sumSubsetQ_const_div {m : Nat} (A : Fin m → Bool) (num den : Nat) :
    sumSubsetQ (fun _ : Fin m => Q.ofNat num / Q.ofNat den) A =
    Q.ofNat (num * setCard A) / Q.ofNat den := by
  unfold sumSubsetQ setCard
  have h1 : sumFinQ m (fun e => if A e then Q.ofNat num / Q.ofNat den else 0) =
      sumFinQ m (fun e => Q.ofNat (if A e then num else 0) * Q.inv (Q.ofNat den)) := by
    apply sumFinQ_congr_pub
    intro e
    cases A e
    · simp [Q.ofNat_zero, Q.zero_mul]
    · simp [Q.div_eq_mul_inv]
  rw [h1, sumFinQ_mul_right_pub, sumFinQ_ofNat_pub, sumFin_eq_listSum,
      listSum_ite_const_pub, Q.div_eq_mul_inv]

/-! ### Partition Fiber & `partsHit` Counting Engine -/

def partOf {n : Nat} (p : Fin n → Fin n) (c : Fin n) : Fin n → Bool :=
  fun x => p x == c

def isPartRep {n : Nat} (p : Fin n → Fin n) (c : Fin n) : Bool :=
  (List.finRange n).any (fun x => p x == c)

def hyperCut {n m : Nat} (inc : Fin m → Fin n → Bool) (Z : Fin n → Bool) (h : Fin m) : Bool :=
  (List.finRange n).any (fun x => inc h x && Z x) &&
  (List.finRange n).any (fun y => inc h y && !Z y)

def partsHit {n m : Nat} (inc : Fin m → Fin n → Bool) (p : Fin n → Fin n) (h : Fin m) : Nat :=
  (List.finRange n).countP (fun c => (List.finRange n).any (fun x => inc h x && (p x == c)))

theorem numParts_eq_countP_rep {n : Nat} (p : Fin n → Fin n) :
    numParts p = (List.finRange n).countP (isPartRep p) := rfl

theorem numParts_pos {n : Nat} (hn : 0 < n) (p : Fin n → Fin n) : 1 ≤ numParts p := by
  have hx : ∃ c ∈ List.finRange n, isPartRep p c = true := by
    let x0 : Fin n := ⟨0, hn⟩
    refine ⟨p x0, mem_finRange (p x0), ?_⟩
    unfold isPartRep
    exact List.any_eq_true.mpr ⟨x0, mem_finRange x0, beq_self_eq_true _⟩
  exact (countP_pos_iff (isPartRep p) (List.finRange n)).mpr hx

theorem part_nonempty_of_rep {n : Nat} {p : Fin n → Fin n} {c : Fin n}
    (hc : isPartRep p c = true) : NonemptySet (partOf p c) := by
  have ⟨x, _, hx⟩ := List.any_eq_true.mp hc
  exact ⟨x, hx⟩

theorem part_proper_of_two_le_numParts {n : Nat} {p : Fin n → Fin n}
    (hq : 2 ≤ numParts p) {c : Fin n} (_hc : isPartRep p c = true) :
    NonemptySet (setCompl (partOf p c)) := by
  have ⟨c1, c2, hne, h1, h2⟩ := (setCard_ge_two_iff (isPartRep p)).mp hq
  cases Classical.em (c = c1) with
  | inl heq =>
    have ⟨y, _, hy⟩ := List.any_eq_true.mp h2
    refine ⟨y, ?_⟩
    unfold setCompl partOf
    have hpy : (p y == c) = false := by
      cases h : (p y == c)
      · rfl
      · exact absurd (heq.symm.trans ((beq_iff_eq.mp h).symm.trans (beq_iff_eq.mp hy))) hne
    rw [hpy]; rfl
  | inr hne1 =>
    have ⟨y, _, hy⟩ := List.any_eq_true.mp h1
    refine ⟨y, ?_⟩
    unfold setCompl partOf
    have hpy : (p y == c) = false := by
      cases h : (p y == c)
      · rfl
      · exact absurd ((beq_iff_eq.mp hy).symm.trans (beq_iff_eq.mp h)) (Ne.symm hne1)
    rw [hpy]; rfl

theorem sum_partOf_card {n : Nat} (p : Fin n → Fin n) :
    sumFin n (fun c => if isPartRep p c then setCard (partOf p c) else 0) = n := by
  have h1 : sumFin n (fun c => if isPartRep p c then setCard (partOf p c) else 0) =
      sumFin n (fun c => setCard (partOf p c)) := by
    apply sumFin_congr_pub
    intro c
    cases hc : isPartRep p c
    · symm
      apply (setCard_eq_zero_iff (partOf p c)).mpr
      intro x
      cases hpx : (p x == c)
      · unfold partOf; exact hpx
      · exfalso
        have htrue : isPartRep p c = true :=
          List.any_eq_true.mpr ⟨x, mem_finRange x, hpx⟩
        rw [htrue] at hc; cases hc
    · rfl
  rw [h1, sumFin_eq_listSum]
  have h2 : listSum (List.finRange n) (fun c => setCard (partOf p c)) =
      listSum (List.finRange n) (fun c => listSum (List.finRange n) (fun x => b2n (p x == c))) := by
    apply listSum_congr_pub
    intro c _
    unfold setCard partOf
    exact (listSum_b2n_pub (fun x => p x == c) _).symm
  rw [h2, listSum_swap_pub]
  have h3 : listSum (List.finRange n) (fun x => listSum (List.finRange n) (fun c => b2n (p x == c))) =
      listSum (List.finRange n) (fun _ => 1) := by
    apply listSum_congr_pub
    intro x _
    rw [listSum_b2n_pub]
    have hcongr : (List.finRange n).countP (fun c => p x == c) =
        (List.finRange n).countP (fun c => c == p x) := by
      apply countP_congr; intro c _
      cases h1 : (p x == c)
      · cases h2 : (c == p x)
        · rfl
        · rw [beq_iff_eq.mp h2, beq_self_eq_true] at h1; cases h1
      · rw [beq_iff_eq.mp h1, beq_self_eq_true]
    rw [hcongr, countP_finRange_beq]
  rw [h3, listSum_const_pub, length_finRange, Nat.one_mul]

theorem exists_part_card_ge_two {n : Nat} (hn : 3 ≤ n) {p : Fin n → Fin n}
    (hq : numParts p = 2) :
    ∃ c : Fin n, isPartRep p c = true ∧ 2 ≤ setCard (partOf p c) ∧ setCard (partOf p c) ≤ n - 1 := by
  cases Classical.em (∃ c : Fin n, isPartRep p c = true ∧ 2 ≤ setCard (partOf p c)) with
  | inl hex =>
    rcases hex with ⟨c, hc, hge2⟩
    have hprop := part_proper_of_two_le_numParts (by omega) hc
    have hpos : 0 < setCard (setCompl (partOf p c)) := (setCard_pos_iff _).mpr hprop
    have hcomp := setCard_compl (partOf p c)
    exact ⟨c, hc, hge2, by omega⟩
  | inr hno =>
    exfalso
    have hle1 : ∀ c : Fin n,
        (if isPartRep p c then setCard (partOf p c) else 0) ≤
        (if isPartRep p c then 1 else 0) := by
      intro c
      cases hc : isPartRep p c
      · exact Nat.le_refl 0
      · simp only [↓reduceIte]
        cases Nat.lt_or_ge (setCard (partOf p c)) 2 with
        | inl hlt => omega
        | inr hge => exact absurd ⟨c, hc, hge⟩ hno
    have hsum := sum_partOf_card p
    have hbound : sumFin n (fun c => if isPartRep p c then setCard (partOf p c) else 0) ≤
        sumFin n (fun c => if isPartRep p c then 1 else 0) :=
      sumFin_le_pub hle1
    have h2 : sumFin n (fun c => if isPartRep p c then 1 else 0) = numParts p := by
      rw [sumFin_eq_listSum, listSum_ite_const_pub, Nat.one_mul]; rfl
    omega

theorem partsHit_le_card {n m : Nat} (inc : Fin m → Fin n → Bool) (p : Fin n → Fin n) (h : Fin m) :
    partsHit inc p h ≤ setCard (inc h) := by
  unfold partsHit
  rw [← sumFin_b2n_pub]
  have hle : sumFin n (fun c => b2n ((List.finRange n).any (fun x => inc h x && (p x == c)))) ≤
      sumFin n (fun c => (List.finRange n).countP (fun x => inc h x && (p x == c))) := by
    apply sumFin_le_pub
    intro c
    cases hany : (List.finRange n).any (fun x => inc h x && (p x == c))
    · exact Nat.zero_le _
    · unfold b2n; simp only [↓reduceIte]
      have ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
      exact (countP_pos_iff _ _).mpr ⟨x, hx, hxp⟩
  have hsum_eq : sumFin n (fun c => (List.finRange n).countP (fun x => inc h x && (p x == c))) =
      setCard (inc h) := by
    rw [sumFin_eq_listSum]
    have h1 : listSum (List.finRange n) (fun c => (List.finRange n).countP (fun x => inc h x && (p x == c))) =
        listSum (List.finRange n) (fun c => listSum (List.finRange n) (fun x => b2n (inc h x && (p x == c)))) :=
      listSum_congr_pub _ (fun c _ => (listSum_b2n_pub _ _).symm)
    rw [h1, listSum_swap_pub]
    have h2 : listSum (List.finRange n) (fun x => listSum (List.finRange n) (fun c => b2n (inc h x && (p x == c)))) =
        listSum (List.finRange n) (fun x => b2n (inc h x)) := by
      apply listSum_congr_pub
      intro x _
      rw [listSum_b2n_pub]
      cases hx : inc h x
      · simp only [Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte]
        exact countP_eq_zero_of_false _ (fun _ => rfl) _
      · simp only [Bool.true_and, b2n, ↓reduceIte]
        have hcongr : (List.finRange n).countP (fun c => p x == c) =
            (List.finRange n).countP (fun c => c == p x) := by
          apply countP_congr; intro c _
          cases h1 : (p x == c)
          · cases h2 : (c == p x)
            · rfl
            · rw [beq_iff_eq.mp h2, beq_self_eq_true] at h1; cases h1
          · rw [beq_iff_eq.mp h1, beq_self_eq_true]
        rw [hcongr, countP_finRange_beq]
    rw [h2, listSum_b2n_pub]; rfl
  omega

theorem partsHit_le_numParts {n m : Nat} (inc : Fin m → Fin n → Bool) (p : Fin n → Fin n) (h : Fin m) :
    partsHit inc p h ≤ numParts p := by
  unfold partsHit numParts
  apply countP_le_of_imp
  intro c hc
  have ⟨x, hx, hxp⟩ := List.any_eq_true.mp hc
  exact List.any_eq_true.mpr ⟨x, hx, ((Bool.and_eq_true _ _).mp hxp).2⟩

theorem crossesPart_iff_two_le_partsHit {n m : Nat} (inc : Fin m → Fin n → Bool)
    (p : Fin n → Fin n) (h : Fin m) :
    crossesPart inc p h = true ↔ 2 ≤ partsHit inc p h := by
  unfold crossesPart partsHit
  constructor
  · intro hc
    have ⟨u, _, hu⟩ := List.any_eq_true.mp hc
    have ⟨hincu, hv_any⟩ := (Bool.and_eq_true _ _).mp hu
    have ⟨v, _, hv⟩ := List.any_eq_true.mp hv_any
    have ⟨hincv, hneB⟩ := (Bool.and_eq_true _ _).mp hv
    have hne : p u ≠ p v := fun heq => by simp [heq] at hneB
    apply (setCard_ge_two_iff _).mpr
    refine ⟨p u, p v, hne, ?_, ?_⟩
    · exact List.any_eq_true.mpr ⟨u, mem_finRange u, by rw [hincu, beq_self_eq_true]; rfl⟩
    · exact List.any_eq_true.mpr ⟨v, mem_finRange v, by rw [hincv, beq_self_eq_true]; rfl⟩
  · intro hge2
    have ⟨c1, c2, hne, h1, h2⟩ := (setCard_ge_two_iff _).mp hge2
    have ⟨u, hu, huP⟩ := List.any_eq_true.mp h1
    have ⟨hincu, hpu⟩ := (Bool.and_eq_true _ _).mp huP
    have ⟨v, hv, hvP⟩ := List.any_eq_true.mp h2
    have ⟨hincv, hpv⟩ := (Bool.and_eq_true _ _).mp hvP
    have hne_uv : (p u != p v) = true :=
      bne_eq_true_of_ne (by rw [beq_iff_eq.mp hpu, beq_iff_eq.mp hpv]; exact hne)
    exact List.any_eq_true.mpr ⟨u, hu, by
      rw [hincu, Bool.true_and]
      exact List.any_eq_true.mpr ⟨v, hv, by rw [hincv, hne_uv]; rfl⟩⟩

/-- Key pointwise identity: summing `hyperCut (partOf p c) h` over all parts `c` of `p`
    equals `partsHit inc p h` if `h` crosses `p`, and `0` otherwise. -/
theorem sum_hyperCut_parts {n m : Nat} (inc : Fin m → Fin n → Bool) (p : Fin n → Fin n) (h : Fin m) :
    sumFin n (fun c => if isPartRep p c then b2n (hyperCut inc (partOf p c) h) else 0) =
    if crossesPart inc p h then partsHit inc p h else 0 := by
  cases hcr : crossesPart inc p h
  · -- Does not cross `p`: every part has `hyperCut = false`
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sumFin_eq_listSum]
    refine Eq.trans (listSum_congr_pub (g := fun _ => 0) (List.finRange n) ?_) (listSum_zero_pub (List.finRange n))
    intro c _
    cases isPartRep p c
    · rfl
    · simp only [↓reduceIte]
      have hcutF : hyperCut inc (partOf p c) h = false := by
        cases hhc : hyperCut inc (partOf p c) h
        · rfl
        · exfalso
          unfold hyperCut partOf at hhc
          have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hhc
          have ⟨u, hu, huP⟩ := List.any_eq_true.mp h1
          have ⟨hincu, hpu⟩ := (Bool.and_eq_true _ _).mp huP
          have ⟨v, hv, hvP⟩ := List.any_eq_true.mp h2
          have ⟨hincv, hpv⟩ := (Bool.and_eq_true _ _).mp hvP
          have hne : p u ≠ p v := by
            intro heq
            rw [← heq, hpu] at hpv; cases hpv
          have hcrT : crossesPart inc p h = true :=
            List.any_eq_true.mpr ⟨u, hu, by
              rw [hincu, Bool.true_and]
              exact List.any_eq_true.mpr ⟨v, hv, by rw [hincv, bne_eq_true_of_ne hne]; rfl⟩⟩
          rw [hcrT] at hcr; cases hcr
      rw [hcutF]; rfl
  · -- Crosses `p`: hits `≥ 2` parts, so `hyperCut (partOf p c) h = true` iff `h` hits `c`
    simp only [↓reduceIte]
    have hge2 : 2 ≤ partsHit inc p h := (crossesPart_iff_two_le_partsHit inc p h).mp hcr
    have ⟨c1, c2, hne12, hc1, hc2⟩ := (setCard_ge_two_iff _).mp hge2
    unfold partsHit
    rw [← sumFin_b2n_pub]
    apply sumFin_congr_pub
    intro c
    cases hhit : (List.finRange n).any (fun x => inc h x && (p x == c))
    · cases isPartRep p c
      · rfl
      · simp only [↓reduceIte]
        have hhcF : hyperCut inc (partOf p c) h = false := by
          unfold hyperCut partOf; rw [hhit]; rfl
        rw [hhcF]
    · have ⟨x, hx, hxp⟩ := List.any_eq_true.mp hhit
      have hrep : isPartRep p c = true :=
        List.any_eq_true.mpr ⟨x, hx, ((Bool.and_eq_true _ _).mp hxp).2⟩
      simp only [hrep, ↓reduceIte]
      have hout : (List.finRange n).any (fun y => inc h y && !(p y == c)) = true := by
        cases Classical.em (c = c1) with
        | inl heq =>
          have ⟨y, hy, hyp⟩ := List.any_eq_true.mp hc2
          have ⟨hincy, hpy⟩ := (Bool.and_eq_true _ _).mp hyp
          refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
          rw [hincy, Bool.true_and]
          have hpyc : (p y == c) = false := by
            cases h' : (p y == c)
            · rfl
            · exact absurd (heq.symm.trans ((beq_iff_eq.mp h').symm.trans (beq_iff_eq.mp hpy))) hne12
          rw [hpyc]; rfl
        | inr hne1 =>
          have ⟨y, hy, hyp⟩ := List.any_eq_true.mp hc1
          have ⟨hincy, hpy⟩ := (Bool.and_eq_true _ _).mp hyp
          refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
          rw [hincy, Bool.true_and]
          have hpyc : (p y == c) = false := by
            cases h' : (p y == c)
            · rfl
            · exact absurd ((beq_iff_eq.mp hpy).symm.trans (beq_iff_eq.mp h')) (Ne.symm hne1)
          rw [hpyc]; rfl
      have hhcT : hyperCut inc (partOf p c) h = true := by
        unfold hyperCut partOf; rw [hhit, hout]; rfl
      rw [hhcT]

/-! ### Trimmed Trees to `assign : Fin M → Option (Fin k × Fin n' × Fin n')` Bridge -/

def findEdgeInList {M n' : Nat} (h : Fin M) :
    List (Fin M × Fin n' × Fin n') → Option (Fin n' × Fin n')
  | [] => none
  | (h', a, b) :: rest => if h' == h then some (a, b) else findEdgeInList h rest

def findColorTree {k n' M : Nat} (T : Fin k → List (Fin M × Fin n' × Fin n')) (h : Fin M) :
    List (Fin k) → Option (Fin k × Fin n' × Fin n')
  | [] => none
  | i :: rest =>
      match findEdgeInList h (T i) with
      | some (a, b) => some (i, a, b)
      | none => findColorTree T h rest

def assignOfTrees {k n' M : Nat} (T : Fin k → List (Fin M × Fin n' × Fin n'))
    (h : Fin M) : Option (Fin k × Fin n' × Fin n') :=
  findColorTree T h (List.finRange k)

theorem findEdgeInList_eq_some_iff {M n' : Nat} {h : Fin M} {a b : Fin n'} :
    ∀ {l : List (Fin M × Fin n' × Fin n')}, NoDup (l.map Prod.fst) →
      (findEdgeInList h l = some (a, b) ↔ (h, a, b) ∈ l)
  | [], _ => by simp [findEdgeInList]
  | (h', x, y) :: rest, .cons hnot hnd => by
    unfold findEdgeInList
    cases hh : (h' == h)
    · simp only [Bool.false_eq_true, ↓reduceIte, findEdgeInList_eq_some_iff hnd]
      constructor
      · intro hm; exact List.Mem.tail _ hm
      · intro hm
        cases hm with
        | head => rw [beq_self_eq_true] at hh; cases hh
        | tail _ hm' => exact hm'
    · have heq : h' = h := beq_iff_eq.mp hh
      subst heq
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · intro ⟨hxa, hyb⟩; rw [hxa, hyb]; exact List.Mem.head _
      · intro hm
        cases hm with
        | head => exact ⟨rfl, rfl⟩
        | tail _ hm' =>
          exfalso
          exact hnot (List.mem_map.mpr ⟨(h', a, b), hm', rfl⟩)

theorem findEdgeInList_isSome_iff {M n' : Nat} {h : Fin M} :
    ∀ {l : List (Fin M × Fin n' × Fin n')},
      (findEdgeInList h l).isSome = true ↔ h ∈ l.map Prod.fst
  | [] => by simp [findEdgeInList]
  | (h', x, y) :: rest => by
    unfold findEdgeInList
    cases hh : (h' == h)
    · simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.mem_cons,
        findEdgeInList_isSome_iff]
      constructor
      · intro hm; exact Or.inr hm
      · intro hm
        cases hm with
        | inl heq => rw [heq, beq_self_eq_true] at hh; cases hh
        | inr hm' => exact hm'
    · have heq : h' = h := beq_iff_eq.mp hh
      subst heq
      simp [List.map_cons]

theorem assignOfTrees_eq_some_iff {k n' M : Nat}
    {T : Fin k → List (Fin M × Fin n' × Fin n')}
    (hnd : ∀ i, NoDup ((T i).map Prod.fst))
    (hdisj : ∀ i j, i ≠ j → ∀ e1 ∈ T i, ∀ e2 ∈ T j, e1.1 ≠ e2.1)
    {h : Fin M} {i : Fin k} {a b : Fin n'} :
    assignOfTrees T h = some (i, a, b) ↔ (h, a, b) ∈ T i := by
  have haux : ∀ (l : List (Fin k)), NoDup l →
      (findColorTree T h l = some (i, a, b) ↔ i ∈ l ∧ (h, a, b) ∈ T i) := by
    intro l hndl
    induction l with
    | nil => simp [findColorTree]
    | cons c rest ih =>
      cases hndl with
      | cons hnot hnd' =>
        unfold findColorTree
        cases hfc : findEdgeInList h (T c) with
        | none =>
          rw [ih hnd']
          constructor
          · intro ⟨hi, hmem⟩; exact ⟨List.Mem.tail _ hi, hmem⟩
          · intro ⟨hi, hmem⟩
            cases hi with
            | head =>
              have hsome : findEdgeInList h (T i) = some (a, b) :=
                (findEdgeInList_eq_some_iff (hnd i)).mpr hmem
              rw [hsome] at hfc; cases hfc
            | tail _ hi' => exact ⟨hi', hmem⟩
        | some p =>
          rcases p with ⟨x, y⟩
          have hmem_c : (h, x, y) ∈ T c := (findEdgeInList_eq_some_iff (hnd c)).mp hfc
          simp only [Option.some.injEq, Prod.mk.injEq]
          constructor
          · intro ⟨hci, hxa, hyb⟩
            rw [← hci, ← hxa, ← hyb]
            exact ⟨List.Mem.head _, hmem_c⟩
          · intro ⟨hi, hmem_i⟩
            cases hi with
            | head =>
              have hsome := (findEdgeInList_eq_some_iff (hnd i)).mpr hmem_i
              rw [hfc] at hsome
              injection hsome with hxy
              exact ⟨rfl, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2⟩
            | tail _ hi' =>
              have hne : c ≠ i := fun heq => hnot (heq ▸ hi')
              exact absurd rfl (hdisj c i hne (h, x, y) hmem_c (h, a, b) hmem_i)
  unfold assignOfTrees
  rw [haux (List.finRange k) (noDup_finRange k)]
  exact ⟨fun h => h.2, fun h => ⟨mem_finRange i, h⟩⟩

theorem trimReach_to_adjReach {n' M : Nat} {T : List (Fin M × Fin n' × Fin n')}
    {adj : Fin n' → Fin n' → Prop}
    (hstep : ∀ e ∈ T, adj e.2.1 e.2.2 ∧ adj e.2.2 e.2.1)
    {x y : Fin n'} (hr : TrimReach T x y) : AdjReach adj x y := by
  induction hr with
  | refl z => exact AdjReach.refl z
  | step e he hlink _ ih =>
    have ⟨h1, h2⟩ := hstep e he
    cases hlink with
    | inl hl => rw [← hl.1]; exact AdjReach.step (hl.2 ▸ h1) ih
    | inr hl => rw [← hl.2]; exact AdjReach.step (hl.1 ▸ h2) ih

/-! ## 2. Lemma 3.3: Root Atom Solver (All `k ≥ 3`, All `L ≥ 4 * k`) -/

/-- Lemma 3.3 (`root_atom_solver`): solves every root atom `RootAtomInstance L n' M`
    for all `k ≥ 3`, `L ≥ 4 * k`, and `n' ≥ 3`. Shared by Claim B and Claim C. -/
theorem root_atom_solver (k L : Nat) (hk : 3 ≤ k) (hL : 4 * k ≤ L) :
    RootAtomSolverHyp k L := by
  intro n' M inst hn'
  have hn0 : 0 < n' := by omega
  have hLpos : 0 < L := by omega
  have hLposQ : (0 : Q) < Q.ofNat L := Q.ofNat_pos hLpos
  have hLneQ : Q.ofNat L ≠ 0 := (Q.ne_of_lt hLposQ).symm
  let incK : Fin k → Fin M → Fin n' → Bool := fun _ => inst.inc
  let Mat : Matroid M := loreaUnionMatroid incK
  let z : Fin M → Q := fun _ => Q.ofNat (3 * k) / Q.ofNat L
  have hz0 : ∀ h : Fin M, (0 : Q) ≤ z h := fun _ =>
    Q.div_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)
  have hz1 : ∀ h : Fin M, z h ≤ (1 : Q) := fun _ => by
    unfold z
    rw [Q.div_le_iff hLposQ, Q.one_mul]
    exact Q.ofNat_le_ofNat.mpr (by omega)
  -- Partition crossing inequality: `3 * eCross1 ≥ L * numParts p` whenever `2 ≤ numParts p`
  have hpart_bound : ∀ p : Fin n' → Fin n',
      Q.ofNat (k * (numParts p - 1)) ≤ sumSubsetQ z (crossesPart inst.inc p) := by
    intro p
    let q := numParts p
    cases Nat.lt_or_ge q 2 with
    | inl hlt2 =>
      have hq1 : q - 1 = 0 := by omega
      rw [show k * (numParts p - 1) = 0 by change k * (q - 1) = 0; rw [hq1]; simp, Q.ofNat_zero]
      unfold sumSubsetQ
      have hzero : sumFinQ M (fun _ => (0 : Q)) = 0 := by
        have h := sumFinQ_ofNat_pub (m := M) (fun _ => 0)
        rw [sumFin_const_pub, Nat.zero_mul, Q.ofNat_zero] at h
        simpa [Q.ofNat_zero] using h
      have hle : sumFinQ M (fun _ => (0 : Q)) ≤ sumFinQ M (fun h => if crossesPart inst.inc p h then z h else 0) := by
        apply sumFinQ_le_pub
        intro h
        cases crossesPart inst.inc p h
        · exact Q.le_refl 0
        · exact hz0 h
      rwa [hzero] at hle
    | inr hge2 =>
      -- Lower bound: `L * q ≤ ∑_{rep c} cut(partOf p c)`
      have hcut_sum_ge : L * q ≤
          sumFin n' (fun c => if isPartRep p c then
            (List.finRange M).countP (hyperCut inst.inc (partOf p c)) else 0) := by
        have hlhs : L * q = sumFin n' (fun c => if isPartRep p c then L else 0) := by
          rw [sumFin_eq_listSum, listSum_ite_const_pub]; rfl
        rw [hlhs]
        apply sumFin_le_pub
        intro c
        cases hc : isPartRep p c
        · exact Nat.le_refl 0
        · simp only [↓reduceIte]
          exact inst.cut_ge (partOf p c)
            (part_nonempty_of_rep hc)
            (part_proper_of_two_le_numParts hge2 hc)
      -- Upper bound: `∑_{rep c} cut(partOf p c) ≤ 3 * eCross1 inst.inc setUniv p`
      have hcut_sum_le :
          sumFin n' (fun c => if isPartRep p c then
            (List.finRange M).countP (hyperCut inst.inc (partOf p c)) else 0) ≤
          3 * setCard (crossesPart inst.inc p) := by
        rw [sumFin_eq_listSum]
        have hswap : listSum (List.finRange n') (fun c => if isPartRep p c then
              (List.finRange M).countP (hyperCut inst.inc (partOf p c)) else 0) =
            listSum (List.finRange M) (fun h =>
              sumFin n' (fun c => if isPartRep p c then b2n (hyperCut inst.inc (partOf p c) h) else 0)) := by
          have h1 : listSum (List.finRange n') (fun c => if isPartRep p c then
                (List.finRange M).countP (hyperCut inst.inc (partOf p c)) else 0) =
              listSum (List.finRange n') (fun c => listSum (List.finRange M)
                (fun h => if isPartRep p c then b2n (hyperCut inst.inc (partOf p c) h) else 0)) := by
            apply listSum_congr_pub
            intro c _
            cases isPartRep p c
            · exact (listSum_zero_pub _).symm
            · exact (listSum_b2n_pub _ _).symm
          rw [h1, listSum_swap_pub]
          apply listSum_congr_pub
          intro h _
          exact (sumFin_eq_listSum _).symm
        rw [hswap]
        have hle3 : listSum (List.finRange M) (fun h =>
              sumFin n' (fun c => if isPartRep p c then b2n (hyperCut inst.inc (partOf p c) h) else 0)) ≤
            listSum (List.finRange M) (fun h => if crossesPart inst.inc p h then 3 else 0) := by
          apply listSum_le_pub
          intro h _
          rw [sum_hyperCut_parts]
          cases crossesPart inst.inc p h
          · exact Nat.le_refl 0
          · simp only [↓reduceIte]
            have hle_c := partsHit_le_card inst.inc p h
            cases inst.inc_card h with
            | inl h2 => omega
            | inr h3 => omega
        rw [listSum_ite_const_pub] at hle3
        exact hle3
      have hnat : k * (q - 1) * L ≤ 3 * k * setCard (crossesPart inst.inc p) := by
        have h1 : L * q ≤ 3 * setCard (crossesPart inst.inc p) := Nat.le_trans hcut_sum_ge hcut_sum_le
        have h2 : k * (L * q) ≤ k * (3 * setCard (crossesPart inst.inc p)) := Nat.mul_le_mul_left k h1
        have h3 : k * (q - 1) * L ≤ k * (L * q) := by
          have : (q - 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
          calc k * (q - 1) * L = k * ((q - 1) * L) := Nat.mul_assoc _ _ _
            _ ≤ k * (q * L) := Nat.mul_le_mul_left k this
            _ = k * (L * q) := by rw [Nat.mul_comm q L]
        calc k * (q - 1) * L ≤ k * (L * q) := h3
          _ ≤ k * (3 * setCard (crossesPart inst.inc p)) := h2
          _ = 3 * k * setCard (crossesPart inst.inc p) := by
            rw [← Nat.mul_assoc, Nat.mul_comm k 3]
      unfold z
      rw [sumSubsetQ_const_div, Q.le_div_iff hLposQ, ← Q.ofNat_mul]
      exact Q.ofNat_le_ofNat.mpr hnat
  -- Apply `loreaUnion_polymatroid_bound` to get full rank AND fractional base `y1 ≤ z`
  have ⟨y1, p, hy1_ind, hy1_le_z, _, _, hy1_lb⟩ := loreaUnion_polymatroid_bound incK z hz0 hz1
  let qPart : Fin n' → Fin n' := meetPart p
  have hcross_eq : ∀ h : Fin M, crossesAny incK p h = crossesPart inst.inc qPart h := by
    intro h
    cases hc : crossesPart inst.inc qPart h
    · cases ha : crossesAny incK p h
      · rfl
      · exfalso
        have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
        have htrue : crossesPart inst.inc qPart h = true :=
          (crossesPart_meetPart_iff inst.inc p h).mpr ⟨i, hi⟩
        rw [htrue] at hc; cases hc
    · have ⟨i, hi⟩ := (crossesPart_meetPart_iff inst.inc p h).mp hc
      exact List.any_eq_true.mpr ⟨i, mem_finRange i, hi⟩
  have hy1_ge_full : Q.ofNat (k * (n' - 1)) ≤ sumFinQ M y1 := by
    have hparts_le : sumFin k (fun i => numParts (p i) - 1) ≤ k * (numParts qPart - 1) := by
      have h1 : sumFin k (fun i => numParts (p i) - 1) ≤ sumFin k (fun _ => numParts qPart - 1) :=
        sumFin_le_pub (fun i => Nat.sub_le_sub_right (numParts_le_meetPart p i) 1)
      rw [sumFin_const_pub, Nat.mul_comm] at h1
      exact h1
    have hadd_nat : k * (n' - 1) ≤ sumFin k (fun i => n' - numParts (p i)) + k * (numParts qPart - 1) := by
      have hsum_eq : sumFin k (fun i => n' - numParts (p i)) + sumFin k (fun i => numParts (p i) - 1) =
          k * (n' - 1) := by
        rw [← sumFin_add_pub]
        have hcongr : sumFin k (fun i => (n' - numParts (p i)) + (numParts (p i) - 1)) =
            sumFin k (fun _ => n' - 1) := by
          apply sumFin_congr_pub
          intro i
          have hpos := numParts_pos hn0 (p i)
          have hle : numParts (p i) ≤ n' := by
            unfold numParts; have := countP_le_length (isPartRep (p i)) (List.finRange n')
            rw [length_finRange] at this; exact this
          omega
        rw [hcongr, sumFin_const_pub, Nat.mul_comm]
      omega
    have h1 := Q.ofNat_le_ofNat.mpr hadd_nat
    rw [Q.ofNat_add] at h1
    have h2 := Q.add_le_add_left (hpart_bound qPart) (Q.ofNat (sumFin k (fun i => n' - numParts (p i))))
    rw [← sumSubsetQ_congr_pred z hcross_eq] at h2
    exact Q.le_trans h1 (Q.le_trans h2 hy1_lb)
  have hrank_le : Mat.rank setUniv ≤ k * (n' - 1) := by
    let trivP : Fin k → Fin n' → Fin n' := fun _ _ => ⟨0, hn0⟩
    have h := loreaUnion_rank_le_dual incK setUniv trivP
    have hnp : ∀ i : Fin k, numParts (trivP i) = 1 := by
      intro i
      unfold numParts trivP
      have hcongr : (List.finRange n').countP (fun c => (List.finRange n').any (fun _ => (⟨0, hn0⟩ : Fin n') == c)) =
          (List.finRange n').countP (fun c => c == (⟨0, hn0⟩ : Fin n')) := by
        apply countP_congr
        intro c _
        cases hc : (c == (⟨0, hn0⟩ : Fin n'))
        · cases hany : (List.finRange n').any (fun _ => (⟨0, hn0⟩ : Fin n') == c)
          · rfl
          · have ⟨_, _, h0c⟩ := List.any_eq_true.mp hany
            rw [(beq_iff_eq.mp h0c).symm, beq_self_eq_true] at hc; cases hc
        · exact List.any_eq_true.mpr ⟨⟨0, hn0⟩, mem_finRange _, by rw [beq_iff_eq.mp hc, beq_self_eq_true]⟩
      rw [hcongr, countP_finRange_beq]
    have hec : eCross incK setUniv trivP = 0 := by
      unfold eCross crossesAny crossesPart trivP
      apply countP_eq_zero_of_false
      intro h
      simp only [bne_self_eq_false, Bool.and_false, list_any_false, setUniv]
    rw [hec, Nat.add_zero] at h
    have hsum : sumFin k (fun i => n' - numParts (trivP i)) = k * (n' - 1) := by
      have h1 : sumFin k (fun i => n' - numParts (trivP i)) = sumFin k (fun _ => n' - 1) :=
        sumFin_congr_pub (fun i => by rw [hnp i])
      rw [h1, sumFin_const_pub, Nat.mul_comm]
    rw [hsum] at h
    exact h
  have hy1_le_rank : sumFinQ M y1 ≤ Q.ofNat (Mat.rank setUniv) := by
    have h := hy1_ind.2 setUniv
    have huniv : sumSubsetQ y1 setUniv = sumFinQ M y1 := by
      unfold sumSubsetQ setUniv; exact sumFinQ_congr_pub (fun _ => rfl)
    rw [← huniv]; exact h
  have hrank_eq : Mat.rank setUniv = k * (n' - 1) := by
    have hge : k * (n' - 1) ≤ Mat.rank setUniv :=
      Q.ofNat_le_ofNat.mp (Q.le_trans hy1_ge_full hy1_le_rank)
    omega
  have hy1_base : InBasePolytope Mat y1 := by
    refine ⟨hy1_ind, Q.le_antisymm hy1_le_rank ?_⟩
    rw [hrank_eq]; exact hy1_ge_full
  -- Weighted-KLS Iterative Rounding on `Mat` with `W h v := 2 * b2n (inst.inc h v)`, `T v := 6 * k`
  let W : Fin M → Fin n' → Nat := fun h v => if inst.inc h v then 2 else 0
  let W_act : Fin n' → Bool := fun v => decide ((List.finRange M).countP (fun h => inst.inc h v) = L)
  let evenV : Fin n' → Bool := fun _ => true
  let T : Fin n' → Nat := fun _ => 6 * k
  have hW_sum : ∀ h : Fin M, sumFin n' (fun v => W h v) ≤ 6 := by
    intro h
    unfold W
    rw [sumFin_eq_listSum, listSum_ite_const_pub]
    change 2 * setCard (inst.inc h) ≤ 6
    cases inst.inc_card h with
    | inl h2 => omega
    | inr h3 => omega
  have hW_even : ∀ v : Fin n', W_act v = true → evenV v = true →
      T v % 2 = 0 ∧ ∀ h : Fin M, W h v % 2 = 0 := by
    intro v _ _
    refine ⟨by unfold T; omega, fun h => by unfold W; cases inst.inc h v <;> simp⟩
  have hy1_deg : ∀ v : Fin n', W_act v = true →
      sumFinQ M (fun h => Q.ofNat (W h v) * y1 h) ≤ Q.ofNat (T v) := by
    intro v hvW
    have hdeg : (List.finRange M).countP (fun h => inst.inc h v) = L := of_decide_eq_true hvW
    have hle1 : sumFinQ M (fun h => Q.ofNat (W h v) * y1 h) ≤
        sumFinQ M (fun h => Q.ofNat (W h v) * z h) :=
      sumFinQ_le_pub (fun h => Q.mul_le_mul_of_nonneg_left (hy1_le_z h) (Q.ofNat_nonneg _))
    have hsum_z : sumFinQ M (fun h => Q.ofNat (W h v) * z h) = Q.ofNat (6 * k) := by
      have h1 : sumFinQ M (fun h => Q.ofNat (W h v) * z h) =
          sumFinQ M (fun h => Q.ofNat (W h v)) * (Q.ofNat (3 * k) / Q.ofNat L) :=
        sumFinQ_mul_right_pub _ _
      rw [h1, sumFinQ_ofNat_pub]
      have hW_deg : sumFin M (fun h => W h v) = 2 * L := by
        unfold W
        rw [sumFin_eq_listSum, listSum_ite_const_pub, hdeg]
      rw [hW_deg, Q.ofNat_mul, Q.mul_assoc, Q.div_mul_cancel hLneQ, ← Q.ofNat_mul]
      exact congrArg Q.ofNat (by omega)
    rw [hsum_z] at hle1
    exact hle1
  have ⟨F, hF_base, hF_deg⟩ := weighted_kls_rounding Mat W W_act evenV T y1 hW_sum hW_even hy1_base hy1_deg
  -- Decompose base `F` into `k` trimmed spanning trees of `Fin n'`
  have hrank_sum : Mat.rank setUniv = sumFin k (fun _ => n' - 1) := by
    rw [hrank_eq, sumFin_const_pub, Nat.mul_comm]
  have ⟨Trees, hT_mem, hT_nd, hT_disj, hT_cov, hT_tree⟩ :=
    loreaUnion_base_to_trees incK (fun _ => n') (fun _ => hn0) (fun _ => Nat.le_refl n')
      (fun _ _ v h => absurd h (Nat.not_le_of_lt v.isLt)) hrank_sum hF_base
  let assign := assignOfTrees Trees
  refine ⟨{
    assign := assign
    valid := fun h i a b hass => by
      have hmem : (h, a, b) ∈ Trees i := (assignOfTrees_eq_some_iff hT_nd hT_disj).mp hass
      have hp := hT_mem i (h, a, b) hmem
      exact ⟨hp.2.2.2.1, hp.2.1, hp.2.2.1⟩
    connected := fun i => by
      refine ⟨hn0, fun x y => ?_⟩
      have hreach : TrimReach (Trees i) x y := (hT_tree i).2.1 x y x.isLt y.isLt
      apply trimReach_to_adjReach _ hreach
      intro e he
      have hass : assign e.1 = some (i, e.2.1, e.2.2) :=
        (assignOfTrees_eq_some_iff hT_nd hT_disj).mpr he
      exact ⟨⟨e.1, Or.inl hass⟩, ⟨e.1, Or.inr hass⟩⟩
    tight_bound := fun v hdeg => by
      have hvW : W_act v = true := decide_eq_true hdeg
      have hbd := hF_deg v hvW
      have hsum_eq : sumSet F (fun h => W h v) =
          2 * (List.finRange M).countP (fun h => F h && inst.inc h v) := by
        unfold sumSet W
        rw [sumFin_eq_listSum]
        have h1 : listSum (List.finRange M) (fun h => if F h then (if inst.inc h v then 2 else 0) else 0) =
            listSum (List.finRange M) (fun h => if F h && inst.inc h v then 2 else 0) :=
          listSum_congr_pub _ (fun h _ => by cases F h <;> cases inst.inc h v <;> rfl)
        rw [h1, listSum_ite_const_pub]
      have hle_F : (List.finRange M).countP (fun h => F h && inst.inc h v) ≤ L - (k - 2) := by
        change sumSet F (fun h => W h v) ≤ 6 * k + 4 at hbd
        omega
      refine Nat.le_trans ?_ hle_F
      apply countP_le_of_imp
      intro h hh
      cases hass : assign h with
      | none => rw [hass] at hh; cases hh
      | some p =>
        rcases p with ⟨i, a, b⟩
        rw [hass] at hh
        have hmem : (h, a, b) ∈ Trees i := (assignOfTrees_eq_some_iff hT_nd hT_disj).mp hass
        have hp := hT_mem i (h, a, b) hmem
        rw [hp.1, Bool.true_and]
        cases (Bool.or_eq_true _ _).mp hh with
        | inl hav => rw [← beq_iff_eq.mp hav]; exact hp.2.1
        | inr hbv => rw [← beq_iff_eq.mp hbv]; exact hp.2.2.1
  }⟩

/-! ## 3. Shared Child-Atom Lemmas (Exported for Both Claim B and Claim C) -/

def isH0_3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .h0_3 => true | _ => false

def isH0_2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .h0_2 => true | _ => false

def isI0_3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .i0_3 => true | _ => false

def isH0Plus {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  (inst.kind h).isH0Plus

def isQ {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  (inst.kind h).isQEdge

def isEi {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (i : Fin k) (h : Fin M) : Bool :=
  inst.kind h == .qEdge i

def isT0_3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) : Bool :=
  match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false

theorem deg_t0_eq' {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    listSum (List.finRange n') (fun v => inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) +
    (List.finRange M).countP (isT0_3 inst) = L := by
  have h := inst.deg_t0_eq
  have hc : (List.finRange M).countP (isT0_3 inst) =
      (List.finRange M).countP (fun h => match inst.kind h with | .i0_3 | .qEdge _ => true | _ => false) :=
    countP_congr _ (fun e _ => by unfold isT0_3; cases inst.kind e <;> rfl)
  rw [hc]; exact h

theorem unused_t0_ge' {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    k - 2 ≤ listSum (List.finRange n') inst.b2FreeAt + (List.finRange M).countP (isI0_3 inst) := by
  have h := inst.unused_t0_ge
  have hc : (List.finRange M).countP (isI0_3 inst) =
      (List.finRange M).countP (fun h => match inst.kind h with | .i0_3 => true | _ => false) :=
    countP_congr _ (fun e _ => by unfold isI0_3; cases inst.kind e <;> rfl)
  rw [hc]; exact h

theorem atomEdgeKind_beq_qEdge_iff {k : Nat} (a : AtomEdgeKind k) (i : Fin k) :
    (a == .qEdge i) = match a with | .qEdge j => j == i | _ => false := by
  cases a with
  | h0_3 =>
    cases h : (AtomEdgeKind.h0_3 == AtomEdgeKind.qEdge i)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (fun hc => by cases hc)
  | h0_2 =>
    cases h : (AtomEdgeKind.h0_2 == AtomEdgeKind.qEdge i)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (fun hc => by cases hc)
  | i0_3 =>
    cases h : (AtomEdgeKind.i0_3 == AtomEdgeKind.qEdge i)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (fun hc => by cases hc)
  | qEdge j =>
    dsimp only
    cases hij : (j == i)
    · cases h : (AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i)
      · rfl
      · have heq := beq_iff_eq.mp h
        injection heq with hji
        rw [hji, beq_self_eq_true] at hij; cases hij
    · rw [beq_iff_eq.mp hij, beq_self_eq_true]

def Ctot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) : Nat :=
  (List.finRange M).countP (isQ inst)

def b0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.b2FreeAt v

def bTot {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.bUsed v + inst.b2FreeAt v

def cv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  inst.totalQ v

def c0v {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => isI0_3 inst h && inst.inc h v)

def av {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => isH0_3 inst h && inst.inc h v)

def hv {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Nat :=
  (List.finRange M).countP (fun h => isH0Plus inst h && inst.inc h v)

def Vtight {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') : Bool :=
  decide (inst.vertexDeg v = L) && decide (inst.b2FreeAt v < k - 2)

theorem inc_card_ge_two {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (h : Fin M) :
    2 ≤ setCard (inst.inc h) := by
  have hc := inst.inc_card h
  cases hk : inst.kind h <;> rw [hk] at hc <;> dsimp only at hc <;> omega

theorem atomEdgeCrosses_singleton {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v : Fin n') (h : Fin M) :
    atomEdgeCrosses inst.inc inst.kind (fun x => x == v) h = inst.inc h v := by
  have hany_v : (List.finRange n').any (fun x => inst.inc h x && (x == v)) = inst.inc h v := by
    cases hvinc : inst.inc h v
    · cases ha : (List.finRange n').any (fun x => inst.inc h x && (x == v))
      · rfl
      · have ⟨x, _, hx⟩ := List.any_eq_true.mp ha
        have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hx
        rw [beq_iff_eq.mp h2, hvinc] at h1; cases h1
    · exact List.any_eq_true.mpr ⟨v, mem_finRange v, by rw [hvinc, beq_self_eq_true]; rfl⟩
  unfold atomEdgeCrosses
  cases hk : inst.kind h with
  | i0_3 => exact hany_v
  | qEdge _ => exact hany_v
  | h0_3 | h0_2 =>
    rw [hany_v]
    cases hvinc : inst.inc h v
    · rfl
    · simp only [Bool.true_and]
      have ⟨x, y, hne, hx, hy⟩ := (setCard_ge_two_iff (inst.inc h)).mp (inc_card_ge_two inst h)
      cases Classical.em (x = v) with
      | inl hxv =>
        refine List.any_eq_true.mpr ⟨y, mem_finRange y, ?_⟩
        rw [hy, Bool.true_and]
        have hyv : (y == v) = false := by
          cases h' : (y == v)
          · rfl
          · exact absurd (hxv.trans (beq_iff_eq.mp h').symm) hne
        rw [hyv]; rfl
      | inr hxv =>
        refine List.any_eq_true.mpr ⟨x, mem_finRange x, ?_⟩
        rw [hx, Bool.true_and]
        have hxvB : (x == v) = false := by
          cases h' : (x == v)
          · rfl
          · exact absurd (beq_iff_eq.mp h') hxv
        rw [hxvB]; rfl

theorem vertexDeg_decomp {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) (v : Fin n') :
    inst.vertexDeg v = hv inst v + bTot inst v + cv inst v := by
  unfold ChildAtomInstance.vertexDeg atomCutSize
  have h1 : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (fun x => x == v)) =
      hv inst v + cv inst v := by
    have hcongr : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (fun x => x == v)) =
        (List.finRange M).countP (fun h => inst.inc h v) :=
      countP_congr _ (fun h _ => atomEdgeCrosses_singleton inst v h)
    rw [hcongr, countP_add_diff (fun h => inst.inc h v) (isH0Plus inst)]
    have hA : (List.finRange M).countP (fun h => inst.inc h v && isH0Plus inst h) = hv inst v :=
      countP_congr _ (fun h _ => Bool.and_comm _ _)
    have hB : (List.finRange M).countP (fun h => inst.inc h v && !isH0Plus inst h) = cv inst v := by
      unfold cv ChildAtomInstance.totalQ
      apply countP_congr
      intro h _
      unfold isH0Plus AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge
      cases inst.kind h <;> cases inst.inc h v <;> rfl
    rw [hA, hB]
  have h2 : listSum (List.finRange n') (fun x =>
        if x == v then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) =
      bTot inst v := by
    rw [listSum_single_pub (noDup_finRange n') (mem_finRange v)]
    unfold bTot ChildAtomInstance.bUsed; omega
  rw [h1, h2]; omega

/-- `(TC)`: For `3 ≤ n'` and any tight vertex `v` (`inst.vertexDeg v = L`),
    `2 * (bUsed v + b0 v) + cv v + c0v v ≤ L - 1`. -/
theorem tight_vertex_TC {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn' : 3 ≤ n') {v : Fin n'} (hdeg : inst.vertexDeg v = L) :
    2 * bTot inst v + cv inst v + c0v inst v ≤ L - 1 := by
  let Z : Fin n' → Bool := fun x => x != v
  have hZcard : setCard Z = n' - 1 := countP_finRange_ne v
  have hcutZ : L + 1 ≤ atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt Z :=
    inst.tight_cut_free Z (by omega) (by omega)
  -- Pointwise identity on `Fin M`: `b2n(cross {v}) + b2n(t0-3edge) = b2n(cross Z) + b2n(t0-3edge && inc v)`
  have hEdgeId : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (fun x => x == v)) +
      (List.finRange M).countP (isT0_3 inst) =
      (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind Z) + (cv inst v + c0v inst v) := by
    have hcv_c0 : cv inst v + c0v inst v =
        (List.finRange M).countP (fun h => isT0_3 inst h && inst.inc h v) := by
      unfold cv ChildAtomInstance.totalQ c0v isI0_3 isT0_3
      rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
      apply sumFin_congr_pub
      intro h
      unfold AtomEdgeKind.isQEdge
      cases inst.kind h <;> cases inst.inc h v <;> rfl
    rw [hcv_c0, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub,
        ← sumFin_add_pub, ← sumFin_add_pub]
    apply sumFin_congr_pub
    intro h
    rw [atomEdgeCrosses_singleton inst v h]
    have hZ_cross : atomEdgeCrosses inst.inc inst.kind Z h =
        match inst.kind h with
        | .h0_3 | .h0_2 => inst.inc h v
        | .i0_3 | .qEdge _ => true := by
      have hhas_other : (List.finRange n').any (fun x => inst.inc h x && (x != v)) = true := by
        have ⟨x, y, hne, hx, hy⟩ := (setCard_ge_two_iff (inst.inc h)).mp (inc_card_ge_two inst h)
        cases Classical.em (x = v) with
        | inl hxv =>
          refine List.any_eq_true.mpr ⟨y, mem_finRange y, ?_⟩
          rw [hy, bne_eq_true_of_ne (fun hyv => hne (hxv.trans hyv.symm))]; rfl
        | inr hxv =>
          refine List.any_eq_true.mpr ⟨x, mem_finRange x, ?_⟩
          rw [hx, bne_eq_true_of_ne hxv]; rfl
      have hnotZ : (List.finRange n').any (fun y => inst.inc h y && !Z y) = inst.inc h v := by
        have hcongr : (List.finRange n').any (fun y => inst.inc h y && !Z y) =
            (List.finRange n').any (fun y => inst.inc h y && (y == v)) := by
          have haux : ∀ l : List (Fin n'),
              l.any (fun y => inst.inc h y && !(y != v)) =
              l.any (fun y => inst.inc h y && (y == v)) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.any_cons, ih]
              cases ha : (a == v) <;> simp [bne, ha]
          exact haux (List.finRange n')
        rw [hcongr]
        cases hvinc : inst.inc h v
        · cases ha : (List.finRange n').any (fun y => inst.inc h y && (y == v))
          · rfl
          · have ⟨y, _, hy⟩ := List.any_eq_true.mp ha
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hy
            rw [beq_iff_eq.mp h2, hvinc] at h1; cases h1
        · exact List.any_eq_true.mpr ⟨v, mem_finRange v, by rw [hvinc, beq_self_eq_true]; rfl⟩
      unfold atomEdgeCrosses
      cases inst.kind h
      · rw [show (List.finRange n').any (fun x => inst.inc h x && Z x) = true from hhas_other,
            Bool.true_and, hnotZ]
      · rw [show (List.finRange n').any (fun x => inst.inc h x && Z x) = true from hhas_other,
            Bool.true_and, hnotZ]
      · exact hhas_other
      · exact hhas_other
    rw [hZ_cross]
    unfold isT0_3
    cases inst.kind h <;> cases inst.inc h v <;> rfl
  -- Vertex-2-edge balance
  have hVertId :
      listSum (List.finRange n') (fun x =>
        if x == v then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) +
      listSum (List.finRange n') (fun x =>
        inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) =
      listSum (List.finRange n') (fun x =>
        if Z x then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) +
      2 * bTot inst v := by
    have h1 : listSum (List.finRange n') (fun x =>
          if x == v then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) =
        bTot inst v := by
      rw [listSum_single_pub (noDup_finRange n') (mem_finRange v)]
      unfold bTot ChildAtomInstance.bUsed; omega
    have hsplit : listSum (List.finRange n') (fun x =>
          inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x)) =
        listSum (List.finRange n') (fun x =>
          if Z x then inst.b2FreeAt x + listSum (List.finRange k) (fun i => inst.b2UsedAt i x) else 0) +
        bTot inst v := by
      rw [← h1, ← listSum_add_pub]
      apply listSum_congr_pub
      intro x _
      unfold Z
      cases hx : (x == v) <;> simp [bne, hx]
    omega
  have hdeg_t0 := deg_t0_eq' inst
  unfold ChildAtomInstance.vertexDeg atomCutSize at hdeg
  dsimp only at hdeg
  unfold atomCutSize at hcutZ
  omega

/-- `(⋆_0)`: Global boundary balance `∑_{v} bUsed v + Ctot ≤ L - (k - 2)`. -/
theorem global_balance_star0 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    sumFin n' (fun v => inst.bUsed v) + Ctot inst ≤ L - (k - 2) := by
  have ht0 := deg_t0_eq' inst
  have hun := unused_t0_ge' inst
  have h1 : listSum (List.finRange n') (fun v => inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) =
      listSum (List.finRange n') inst.b2FreeAt + sumFin n' (fun v => inst.bUsed v) := by
    rw [listSum_add_pub, sumFin_eq_listSum]; rfl
  have h2 : (List.finRange M).countP (isT0_3 inst) =
      (List.finRange M).countP (isI0_3 inst) + Ctot inst := by
    unfold Ctot isQ isT0_3 isI0_3
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
    apply sumFin_congr_pub
    intro h
    unfold AtomEdgeKind.isQEdge
    cases inst.kind h <;> rfl
  omega

theorem color_sum_eq_global {k L n' M : Nat} (inst : ChildAtomInstance k L n' M) :
    sumFin k (fun i => sumFin n' (fun v => inst.b2UsedAt i v) + (List.finRange M).countP (isEi inst i)) =
    sumFin n' (fun v => inst.bUsed v) + Ctot inst := by
  rw [sumFin_add_pub]
  have h1 : sumFin k (fun i => sumFin n' (fun v => inst.b2UsedAt i v)) =
      sumFin n' (fun v => inst.bUsed v) := by
    rw [sumFin_eq_listSum, sumFin_eq_listSum]
    have hcongr : listSum (List.finRange k) (fun i => sumFin n' (fun v => inst.b2UsedAt i v)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange n') (fun v => inst.b2UsedAt i v)) :=
      listSum_congr_pub _ (fun i _ => sumFin_eq_listSum _)
    rw [hcongr, listSum_swap_pub]; rfl
  have h2 : sumFin k (fun i => (List.finRange M).countP (isEi inst i)) = Ctot inst := by
    unfold Ctot isQ isEi
    rw [sumFin_eq_listSum]
    have hcongr : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => inst.kind h == .qEdge i)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n (inst.kind h == .qEdge i))) :=
      listSum_congr_pub _ (fun i _ => (listSum_b2n_pub _ _).symm)
    rw [hcongr, listSum_swap_pub, ← listSum_b2n_pub]
    apply listSum_congr_pub
    intro h _
    rw [listSum_b2n_pub]
    cases hk : inst.kind h with
    | h0_3 | h0_2 | i0_3 =>
      simp only [AtomEdgeKind.isQEdge, b2n, Bool.false_eq_true, ↓reduceIte]
      exact countP_eq_zero_of_false _ (fun i => atomEdgeKind_beq_qEdge_iff _ i) _
    | qEdge j =>
      simp only [AtomEdgeKind.isQEdge, b2n, ↓reduceIte]
      have hbeq : (List.finRange k).countP (fun i => AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i) =
          (List.finRange k).countP (fun i => i == j) := by
        apply countP_congr
        intro i _
        rw [atomEdgeKind_beq_qEdge_iff]; dsimp only
        cases hij : (i == j)
        · cases hji : (j == i)
          · rfl
          · rw [beq_iff_eq.mp hji, beq_self_eq_true] at hij; cases hij
        · rw [beq_iff_eq.mp hij, beq_self_eq_true]
      rw [hbeq, countP_finRange_beq]
  rw [h1, h2]

/-! ### Lemma 3.5: Exact Cut Identities `(⋆)` and `(⋆⋆)` -/

def cutSumH0Plus {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') : Nat :=
  sumFin n' (fun c => if isPartRep p c then
    (List.finRange M).countP (fun h => isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0)

def cutSumH0PlusSkip {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') (c1 : Fin n') : Nat :=
  sumFin n' (fun c => if isPartRep p c && (c != c1) then
    (List.finRange M).countP (fun h => isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0)

theorem cutSumH0Plus_eq_partsHit {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') :
    cutSumH0Plus inst p =
    sumFin M (fun h => if isH0Plus inst h && crossesPart inst.inc p h then partsHit inst.inc p h else 0) := by
  unfold cutSumH0Plus
  rw [sumFin_eq_listSum, sumFin_eq_listSum]
  have h1 : listSum (List.finRange n') (fun c => if isPartRep p c then
        (List.finRange M).countP (fun h => isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0) =
      listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
        if isPartRep p c then b2n (isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0)) := by
    apply listSum_congr_pub
    intro c _
    cases isPartRep p c
    · exact (listSum_zero_pub _).symm
    · exact (listSum_b2n_pub _ _).symm
  rw [h1, listSum_swap_pub]
  apply listSum_congr_pub
  intro h _
  cases hH : isH0Plus inst h
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Eq.trans (listSum_congr_pub (g := fun _ => 0) (List.finRange n') ?_) (listSum_zero_pub (List.finRange n'))
    intro c _; cases isPartRep p c <;> rfl
  · simp only [Bool.true_and]
    rw [← sumFin_eq_listSum, sum_hyperCut_parts]

theorem partsHit_two_of_card_two {n m : Nat} {inc : Fin m → Fin n → Bool}
    {p : Fin n → Fin n} {h : Fin m} (hcard : setCard (inc h) = 2) :
    partsHit inc p h = if crossesPart inc p h then 2 else 1 := by
  have hle2 : partsHit inc p h ≤ 2 := hcard ▸ partsHit_le_card inc p h
  cases hcr : crossesPart inc p h
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlt2 : partsHit inc p h < 2 := by
      cases Nat.lt_or_ge (partsHit inc p h) 2 with
      | inl hlt => exact hlt
      | inr hge =>
        have ht := (crossesPart_iff_two_le_partsHit inc p h).mpr hge
        rw [ht] at hcr; cases hcr
    have hpos : 1 ≤ partsHit inc p h := by
      have ⟨x, hx⟩ := (setCard_pos_iff (inc h)).mp (by omega)
      unfold partsHit
      exact (countP_pos_iff _ _).mpr ⟨p x, mem_finRange (p x),
        List.any_eq_true.mpr ⟨x, mem_finRange x, by rw [hx, beq_self_eq_true]; rfl⟩⟩
    omega
  · simp only [↓reduceIte]
    have hge2 : 2 ≤ partsHit inc p h := (crossesPart_iff_two_le_partsHit inc p h).mp hcr
    omega

/-- **Lemma 3.5(1) Exact Identity `(⋆)`:**
    `cutSumH0Plus inst p + L + eCross1 inst.inc (isQ inst) p = ∑_{rep c} atomCutSize(partOf p c) + eCross1 inst.inc (isI0_3 inst) p`. -/
theorem cut_identity_star_exact {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (p : Fin n' → Fin n') :
    cutSumH0Plus inst p + L + eCross1 inst.inc (isQ inst) p =
    sumFin n' (fun c => if isPartRep p c then
      atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) +
    eCross1 inst.inc (isI0_3 inst) p := by
  -- Expand vertex 2-edge part of `∑ atomCutSize`: equals `∑_v bTot v`
  have hVert : sumFin n' (fun c => if isPartRep p c then
        listSum (List.finRange n') (fun v =>
          if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
        else 0) =
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    rw [sumFin_eq_listSum]
    have h1 : listSum (List.finRange n') (fun c => if isPartRep p c then
          listSum (List.finRange n') (fun v =>
            if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
          else 0) =
        listSum (List.finRange n') (fun c => listSum (List.finRange n') (fun v =>
          if isPartRep p c && partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)) := by
      apply listSum_congr_pub
      intro c _
      cases isPartRep p c
      · exact (listSum_zero_pub _).symm
      · apply listSum_congr_pub; intro v _; simp
    rw [h1, listSum_swap_pub]
    apply listSum_congr_pub
    intro v _
    have hcongr : listSum (List.finRange n') (fun c =>
          if isPartRep p c && partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) =
        listSum (List.finRange n') (fun c =>
          if c == p v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      apply listSum_congr_pub
      intro c _
      cases hc : (c == p v)
      · have hpf : partOf p c v = false := by
          unfold partOf
          cases h' : (p v == c)
          · rfl
          · rw [(beq_iff_eq.mp h').symm, beq_self_eq_true] at hc; cases hc
        rw [hpf, Bool.and_false]
      · have heq : c = p v := beq_iff_eq.mp hc
        subst heq
        have hrep : isPartRep p (p v) = true :=
          List.any_eq_true.mpr ⟨v, mem_finRange v, beq_self_eq_true _⟩
        have hpt : partOf p (p v) v = true := beq_self_eq_true _
        rw [hrep, hpt]; rfl
    rw [hcongr, listSum_single_pub (noDup_finRange n') (mem_finRange (p v))]
  -- Expand edge part of `∑ atomCutSize`
  have hAtomSplit : sumFin n' (fun c => if isPartRep p c then
        atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) =
      sumFin M (fun h => sumFin n' (fun c => if isPartRep p c then
        b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)) +
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    have hsplit : sumFin n' (fun c => if isPartRep p c then
          atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) =
        sumFin n' (fun c => if isPartRep p c then
          (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) +
        sumFin n' (fun c => if isPartRep p c then
          listSum (List.finRange n') (fun v =>
            if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) else 0) := by
      rw [← sumFin_add_pub]
      apply sumFin_congr_pub
      intro c; unfold atomCutSize; cases isPartRep p c <;> simp
    have hswap : sumFin n' (fun c => if isPartRep p c then
          (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) =
        sumFin M (fun h => sumFin n' (fun c => if isPartRep p c then
          b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)) := by
      rw [sumFin_eq_listSum, sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if isPartRep p c then
            (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
            if isPartRep p c then b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)) := by
        apply listSum_congr_pub; intro c _
        cases isPartRep p c
        · exact (listSum_zero_pub _).symm
        · exact (listSum_b2n_pub _ _).symm
      rw [h1, listSum_swap_pub]
      exact listSum_congr_pub _ (fun h _ => (sumFin_eq_listSum _).symm)
    rw [hsplit, hswap, hVert]
  -- Pointwise edge identity across `Fin M`
  have hEdgeSum :
      cutSumH0Plus inst p +
      (List.finRange M).countP (isT0_3 inst) +
      eCross1 inst.inc (isQ inst) p =
      sumFin M (fun h => sumFin n' (fun c => if isPartRep p c then
        b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)) +
      eCross1 inst.inc (isI0_3 inst) p := by
    rw [cutSumH0Plus_eq_partsHit]
    unfold eCross1
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub,
        ← sumFin_add_pub, ← sumFin_add_pub, ← sumFin_add_pub]
    apply sumFin_congr_pub
    intro h
    have hhit_rep : sumFin n' (fun c => if isPartRep p c then
          b2n ((List.finRange n').any (fun x => inst.inc h x && (p x == c))) else 0) =
        partsHit inst.inc p h := by
      unfold partsHit
      rw [← sumFin_b2n_pub]
      apply sumFin_congr_pub
      intro c
      cases ha : (List.finRange n').any (fun x => inst.inc h x && (p x == c))
      · cases isPartRep p c <;> rfl
      · have ⟨x, hx, hxp⟩ := List.any_eq_true.mp ha
        have hrep : isPartRep p c = true :=
          List.any_eq_true.mpr ⟨x, hx, ((Bool.and_eq_true _ _).mp hxp).2⟩
        rw [hrep]; rfl
    have hcard := inst.inc_card h
    cases hk : inst.kind h with
    | h0_3 | h0_2 =>
      have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
      have hQ : isQ inst h = false := by unfold isQ; rw [hk]; rfl
      have hI : isI0_3 inst h = false := by unfold isI0_3; rw [hk]
      have hT0 : isT0_3 inst h = false := by unfold isT0_3; rw [hk]
      have hAE : ∀ c, atomEdgeCrosses inst.inc inst.kind (partOf p c) h =
          hyperCut inst.inc (partOf p c) h := fun c => by
        unfold atomEdgeCrosses hyperCut; rw [hk]
      have hcongr : sumFin n' (fun c => if isPartRep p c then
            b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0) =
          sumFin n' (fun c => if isPartRep p c then
            b2n (hyperCut inst.inc (partOf p c) h) else 0) :=
        sumFin_congr_pub (fun c => by rw [hAE c])
      rw [hcongr, sum_hyperCut_parts]
      simp only [hH, hQ, hI, hT0, Bool.true_and, Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    | i0_3 =>
      rw [hk] at hcard; dsimp only at hcard
      have hp2 := partsHit_two_of_card_two (p := p) hcard
      have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
      have hQ : isQ inst h = false := by unfold isQ; rw [hk]; rfl
      have hI : isI0_3 inst h = true := by unfold isI0_3; rw [hk]
      have hT0 : isT0_3 inst h = true := by unfold isT0_3; rw [hk]
      have hAE : ∀ c, atomEdgeCrosses inst.inc inst.kind (partOf p c) h =
          (List.finRange n').any (fun x => inst.inc h x && (p x == c)) := fun c => by
        unfold atomEdgeCrosses partOf; rw [hk]
      have hcongr : sumFin n' (fun c => if isPartRep p c then
            b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0) =
          partsHit inst.inc p h := by
        rw [← hhit_rep]; exact sumFin_congr_pub (fun c => by rw [hAE c])
      rw [hcongr, hH, hQ, hI, hT0, hp2]
      cases crossesPart inst.inc p h <;> simp [b2n]
    | qEdge _ =>
      rw [hk] at hcard; dsimp only at hcard
      have hp2 := partsHit_two_of_card_two (p := p) hcard
      have hH : isH0Plus inst h = false := by unfold isH0Plus; rw [hk]; rfl
      have hQ : isQ inst h = true := by unfold isQ; rw [hk]; rfl
      have hI : isI0_3 inst h = false := by unfold isI0_3; rw [hk]
      have hT0 : isT0_3 inst h = true := by unfold isT0_3; rw [hk]
      have hAE : ∀ c, atomEdgeCrosses inst.inc inst.kind (partOf p c) h =
          (List.finRange n').any (fun x => inst.inc h x && (p x == c)) := fun c => by
        unfold atomEdgeCrosses partOf; rw [hk]
      have hcongr : sumFin n' (fun c => if isPartRep p c then
            b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0) =
          partsHit inst.inc p h := by
        rw [← hhit_rep]; exact sumFin_congr_pub (fun c => by rw [hAE c])
      rw [hcongr, hH, hQ, hI, hT0, hp2]
      cases crossesPart inst.inc p h <;> simp [b2n]
  have ht0 := deg_t0_eq' inst
  rw [hAtomSplit]
  omega

/-- **Lemma 3.5(1) Lower Bound (`q = 2`):** `L + 1 ≤ cutSumH0Plus inst p + eCross1 inst.inc (isQ inst) p`. -/
theorem cut_identity_star_q2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn' : 3 ≤ n') {p : Fin n' → Fin n'} (hq : numParts p = 2) :
    L + 1 ≤ cutSumH0Plus inst p + eCross1 inst.inc (isQ inst) p := by
  have hex := cut_identity_star_exact inst p
  have ⟨c0, hc0_rep, hc0_ge2, hc0_le⟩ := exists_part_card_ge_two hn' hq
  have hsum_ge : 2 * L + 1 ≤ sumFin n' (fun c => if isPartRep p c then
      atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) := by
    have hlow : sumFin n' (fun c => (if isPartRep p c then L else 0) + (if c == c0 then 1 else 0)) ≤
        sumFin n' (fun c => if isPartRep p c then
          atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) := by
      apply sumFin_le_pub
      intro c
      cases hrep : isPartRep p c
      · have hne : (c == c0) = false := by
          cases h : (c == c0)
          · rfl
          · rw [beq_iff_eq.mp h, hc0_rep] at hrep; cases hrep
        rw [hne]; simp
      · cases hcc0 : (c == c0)
        · simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          exact inst.cut_ge (partOf p c) (part_nonempty_of_rep hrep)
        · have heq : c = c0 := beq_iff_eq.mp hcc0
          subst heq
          simp only [↓reduceIte]
          exact inst.tight_cut_free (partOf p c) hc0_ge2 hc0_le
    rw [sumFin_add_pub, sumFin_single_pub] at hlow
    have hL2 : sumFin n' (fun c => if isPartRep p c then L else 0) = 2 * L := by
      rw [sumFin_eq_listSum, listSum_ite_const_pub]
      change L * numParts p = 2 * L
      rw [hq, Nat.mul_comm]
    rw [hL2] at hlow
    exact hlow
  omega

/-- **Lemma 3.5(1) Lower Bound (All `q ≥ 2`):** `(numParts p - 1) * L ≤ cutSumH0Plus inst p + eCross1 inst.inc (isQ inst) p`. -/
theorem cut_identity_star_ge2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {p : Fin n' → Fin n'} (hq : 2 ≤ numParts p) :
    (numParts p - 1) * L ≤ cutSumH0Plus inst p + eCross1 inst.inc (isQ inst) p := by
  have hex := cut_identity_star_exact inst p
  have hsum_ge : numParts p * L ≤ sumFin n' (fun c => if isPartRep p c then
      atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) := by
    have h1 : numParts p * L = sumFin n' (fun c => if isPartRep p c then L else 0) := by
      rw [sumFin_eq_listSum, listSum_ite_const_pub, Nat.mul_comm]; rfl
    rw [h1]
    apply sumFin_le_pub
    intro c
    cases hrep : isPartRep p c
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]
      exact inst.cut_ge (partOf p c) (part_nonempty_of_rep hrep)
  have hmul : (numParts p - 1) * L + L = numParts p * L := by
    calc (numParts p - 1) * L + L = (numParts p - 1) * L + 1 * L := by rw [Nat.one_mul]
      _ = ((numParts p - 1) + 1) * L := (Nat.add_mul _ _ _).symm
      _ = numParts p * L := by congr 1; omega
  omega

/-- **Lemma 3.5(2) Isolated-`v1` Cut Identity `(⋆⋆)` (All `q ≥ 2`):**
    `(numParts p - 2) * L + bTot inst v1 ≤ cutSumH0PlusSkip inst p (p v1) + eCross1 inst.inc (fun h => isQ inst h && !inst.inc h v1) p`. -/
theorem cut_identity_star_star {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {p : Fin n' → Fin n'} (hq : 2 ≤ numParts p) (v1 : Fin n') :
    (numParts p - 2) * L + bTot inst v1 ≤
      cutSumH0PlusSkip inst p (p v1) +
      eCross1 inst.inc (fun h => isQ inst h && !inst.inc h v1) p := by
  let c1 : Fin n' := p v1
  have hc1_rep : isPartRep p c1 = true :=
    List.any_eq_true.mpr ⟨v1, mem_finRange v1, beq_self_eq_true _⟩
  have hskip_count : (List.finRange n').countP (fun c => isPartRep p c && (c != c1)) = numParts p - 1 := by
    have hrem := countP_remove_one (isPartRep p) (noDup_finRange n') (mem_finRange c1)
    have hcongr : (List.finRange n').countP (fun c => isPartRep p c && (c != c1)) =
        (List.finRange n').countP (fun c => (c != c1) && isPartRep p c) :=
      countP_congr _ (fun c _ => Bool.and_comm _ _)
    rw [hcongr]
    rw [hc1_rep] at hrem
    change (List.finRange n').countP (fun c => (c != c1) && isPartRep p c) + 1 = numParts p at hrem
    omega
  -- Lower bound on sum of `atomCutSize` over parts `c ≠ c1`
  have hLHS_ge : (numParts p - 1) * L ≤ sumFin n' (fun c => if isPartRep p c && (c != c1) then
      atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) := by
    have h1 : (numParts p - 1) * L = sumFin n' (fun c => if isPartRep p c && (c != c1) then L else 0) := by
      rw [sumFin_eq_listSum, listSum_ite_const_pub, hskip_count, Nat.mul_comm]
    rw [h1]
    apply sumFin_le_pub
    intro c
    cases hc : (isPartRep p c && (c != c1))
    · exact Nat.le_refl 0
    · simp only [↓reduceIte]
      exact inst.cut_ge (partOf p c) (part_nonempty_of_rep ((Bool.and_eq_true _ _).mp hc).1)
  -- Vertex 2-edges in parts `c ≠ c1` are bounded by `∑_{v ≠ v1} bTot v = (∑_v bTot v) - bTot v1`
  have hVert_le : sumFin n' (fun c => if isPartRep p c && (c != c1) then
        listSum (List.finRange n') (fun v =>
          if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
        else 0) + bTot inst v1 ≤
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    have hswap : sumFin n' (fun c => if isPartRep p c && (c != c1) then
          listSum (List.finRange n') (fun v =>
            if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
          else 0) =
        listSum (List.finRange n') (fun v =>
          if p v != c1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      rw [sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if isPartRep p c && (c != c1) then
            listSum (List.finRange n') (fun v =>
              if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
            else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange n') (fun v =>
            if isPartRep p c && (c != c1) && partOf p c v then
              inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)) := by
        apply listSum_congr_pub; intro c _
        cases (isPartRep p c && (c != c1))
        · exact (listSum_zero_pub _).symm
        · apply listSum_congr_pub; intro v _; simp
      rw [h1, listSum_swap_pub]
      apply listSum_congr_pub
      intro v _
      have hcongr : listSum (List.finRange n') (fun c =>
            if isPartRep p c && (c != c1) && partOf p c v then
              inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) =
          listSum (List.finRange n') (fun c =>
            if c == p v then
              (if p v != c1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0)
            else 0) := by
        apply listSum_congr_pub; intro c _
        cases hc : (c == p v)
        · have hpf : partOf p c v = false := by
            unfold partOf
            cases h' : (p v == c)
            · rfl
            · rw [(beq_iff_eq.mp h').symm, beq_self_eq_true] at hc; cases hc
          rw [hpf, Bool.and_false]; rfl
        · have heq : c = p v := beq_iff_eq.mp hc
          subst heq
          have hrep : isPartRep p (p v) = true :=
            List.any_eq_true.mpr ⟨v, mem_finRange v, beq_self_eq_true _⟩
          have hpt : partOf p (p v) v = true := beq_self_eq_true _
          rw [hrep, hpt, Bool.true_and, Bool.and_true]; rfl
      rw [hcongr, listSum_single_pub (noDup_finRange n') (mem_finRange (p v))]
    rw [hswap]
    have hbv1 : bTot inst v1 = listSum (List.finRange n') (fun v =>
        if v == v1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      rw [listSum_single_pub (noDup_finRange n') (mem_finRange v1)]
      unfold bTot ChildAtomInstance.bUsed; omega
    rw [hbv1, ← listSum_add_pub]
    apply listSum_le_pub
    intro v _
    cases hv1 : (v == v1)
    · cases (p v != c1) <;> simp
    · have heq : v = v1 := beq_iff_eq.mp hv1
      subst heq
      have hpc : (p v != c1) = false := by unfold c1; simp
      rw [hpc]; simp
  -- Edge-by-edge upper bound for parts `c ≠ c1`
  have hEdge_le :
      sumFin n' (fun c => if isPartRep p c && (c != c1) then
        (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) ≤
      cutSumH0PlusSkip inst p c1 +
      (List.finRange M).countP (isT0_3 inst) +
      eCross1 inst.inc (fun h => isQ inst h && !inst.inc h v1) p := by
    have hswapL : sumFin n' (fun c => if isPartRep p c && (c != c1) then
          (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) =
        sumFin M (fun h => sumFin n' (fun c => if isPartRep p c && (c != c1) then
          b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)) := by
      rw [sumFin_eq_listSum, sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if isPartRep p c && (c != c1) then
            (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
            if isPartRep p c && (c != c1) then b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)) := by
        apply listSum_congr_pub; intro c _
        cases (isPartRep p c && (c != c1))
        · exact (listSum_zero_pub _).symm
        · exact (listSum_b2n_pub _ _).symm
      rw [h1, listSum_swap_pub]
      exact listSum_congr_pub _ (fun h _ => (sumFin_eq_listSum _).symm)
    have hswapR : cutSumH0PlusSkip inst p c1 =
        sumFin M (fun h => sumFin n' (fun c => if isPartRep p c && (c != c1) then
          b2n (isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0)) := by
      unfold cutSumH0PlusSkip
      rw [sumFin_eq_listSum, sumFin_eq_listSum]
      have h1 : listSum (List.finRange n') (fun c => if isPartRep p c && (c != c1) then
            (List.finRange M).countP (fun h => isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0) =
          listSum (List.finRange n') (fun c => listSum (List.finRange M) (fun h =>
            if isPartRep p c && (c != c1) then b2n (isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0)) := by
        apply listSum_congr_pub; intro c _
        cases (isPartRep p c && (c != c1))
        · exact (listSum_zero_pub _).symm
        · exact (listSum_b2n_pub _ _).symm
      rw [h1, listSum_swap_pub]
      exact listSum_congr_pub _ (fun h _ => (sumFin_eq_listSum _).symm)
    rw [hswapL, hswapR]
    unfold eCross1
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub, ← sumFin_add_pub]
    apply sumFin_le_pub
    intro h
    have hcard := inst.inc_card h
    cases hk : inst.kind h with
    | h0_3 | h0_2 =>
      have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
      have hcongr : sumFin n' (fun c => if isPartRep p c && (c != c1) then
            b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0) =
          sumFin n' (fun c => if isPartRep p c && (c != c1) then
            b2n (isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0) :=
        sumFin_congr_pub (fun c => by unfold atomEdgeCrosses hyperCut; rw [hk, hH, Bool.true_and])
      rw [hcongr]; omega
    | i0_3 =>
      rw [hk] at hcard; dsimp only at hcard
      have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
      have hT0 : isT0_3 inst h = true := by unfold isT0_3; rw [hk]
      have hle_parts : sumFin n' (fun c => if isPartRep p c && (c != c1) then
            b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0) ≤
          partsHit inst.inc p h := by
        unfold partsHit
        rw [← sumFin_b2n_pub]
        apply sumFin_le_pub
        intro c
        unfold atomEdgeCrosses partOf; rw [hk]
        cases (isPartRep p c && (c != c1))
        · exact Nat.zero_le _
        · exact Nat.le_refl _
      have hp2 := partsHit_two_of_card_two (p := p) hcard
      cases hcr : crossesPart inst.inc p h
      · rw [hcr] at hp2; simp only [Bool.false_eq_true, ↓reduceIte] at hp2
        rw [hT0]
        have hb1 : b2n true = 1 := rfl
        omega
      · -- `h` crosses `p`: every part `c ≠ c1` hit by `h` also has `hyperCut (partOf p c) h = true`!
        have hge2 : 2 ≤ partsHit inst.inc p h := (crossesPart_iff_two_le_partsHit inst.inc p h).mp hcr
        have ⟨ca, cb, hneab, hca, hcb⟩ := (setCard_ge_two_iff _).mp hge2
        have hcut_eq : sumFin n' (fun c => if isPartRep p c && (c != c1) then
              b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0) =
            sumFin n' (fun c => if isPartRep p c && (c != c1) then
              b2n (isH0Plus inst h && hyperCut inst.inc (partOf p c) h) else 0) := by
          apply sumFin_congr_pub
          intro c
          cases hc : (isPartRep p c && (c != c1))
          · rfl
          · simp only [↓reduceIte, hH, Bool.true_and]
            unfold atomEdgeCrosses hyperCut partOf; rw [hk]
            cases hhit : (List.finRange n').any (fun x => inst.inc h x && (p x == c))
            · rfl
            · simp only [Bool.true_and]
              have hout : (List.finRange n').any (fun y => inst.inc h y && !(p y == c)) = true := by
                cases Classical.em (c = ca) with
                | inl heq =>
                  have ⟨y, hy, hyp⟩ := List.any_eq_true.mp hcb
                  have ⟨hincy, hpy⟩ := (Bool.and_eq_true _ _).mp hyp
                  refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
                  rw [hincy, Bool.true_and]
                  cases h' : (p y == c)
                  · rfl
                  · exact absurd (heq.symm.trans ((beq_iff_eq.mp h').symm.trans (beq_iff_eq.mp hpy))) hneab
                | inr hnea =>
                  have ⟨y, hy, hyp⟩ := List.any_eq_true.mp hca
                  have ⟨hincy, hpy⟩ := (Bool.and_eq_true _ _).mp hyp
                  refine List.any_eq_true.mpr ⟨y, hy, ?_⟩
                  rw [hincy, Bool.true_and]
                  cases h' : (p y == c)
                  · rfl
                  · exact absurd ((beq_iff_eq.mp hpy).symm.trans (beq_iff_eq.mp h')) (Ne.symm hnea)
              rw [hout]
        rw [hcut_eq]; omega
    | qEdge j =>
      rw [hk] at hcard; dsimp only at hcard
      have hQ : isQ inst h = true := by unfold isQ; rw [hk]; rfl
      have hT0 : isT0_3 inst h = true := by unfold isT0_3; rw [hk]
      let a := sumFin n' (fun c => if isPartRep p c && (c != c1) then
          b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c) h) else 0)
      have ha_eq : a = (List.finRange n').countP (fun c =>
          isPartRep p c && (c != c1) && (List.finRange n').any (fun x => inst.inc h x && (p x == c))) := by
        unfold a
        rw [← sumFin_b2n_pub]
        apply sumFin_congr_pub
        intro c
        unfold atomEdgeCrosses partOf; rw [hk]
        cases (isPartRep p c && (c != c1)) <;> rfl
      have ha_le2 : a ≤ 2 := by
        have hle : a ≤ partsHit inst.inc p h := by
          rw [ha_eq]; unfold partsHit
          exact countP_le_of_imp _ _ (fun c hc => ((Bool.and_eq_true _ _).mp hc).2) _
        have h2 := partsHit_le_card inst.inc p h
        omega
      cases Nat.lt_or_ge a 2 with
      | inl hlt2 =>
        rw [hT0]
        change a ≤ _ + b2n true + _
        unfold b2n; simp; omega
      | inr hge2 =>
        have ha2 : a = 2 := by omega
        have ⟨ca, cb, hneab, hca, hcb⟩ := (setCard_ge_two_iff _).mp (ha_eq ▸ hge2)
        have hca_ne1 : ca ≠ c1 := fun heq => by
          have := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hca).1).2
          rw [heq] at this; simp at this
        have hcb_ne1 : cb ≠ c1 := fun heq => by
          have := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hcb).1).2
          rw [heq] at this; simp at this
        have hca_hit : (List.finRange n').any (fun x => inst.inc h x && (p x == ca)) = true :=
          ((Bool.and_eq_true _ _).mp hca).2
        have hcb_hit : (List.finRange n').any (fun x => inst.inc h x && (p x == cb)) = true :=
          ((Bool.and_eq_true _ _).mp hcb).2
        have hcrT : crossesPart inst.inc p h = true := by
          apply (crossesPart_iff_two_le_partsHit inst.inc p h).mpr
          exact (setCard_ge_two_iff _).mpr ⟨ca, cb, hneab, hca_hit, hcb_hit⟩
        have hnoV1 : inst.inc h v1 = false := by
          cases hv1 : inst.inc h v1
          · rfl
          · exfalso
            have hc1_hit : (List.finRange n').any (fun x => inst.inc h x && (p x == c1)) = true :=
              List.any_eq_true.mpr ⟨v1, mem_finRange v1, by rw [hv1, beq_self_eq_true]; rfl⟩
            -- Three distinct parts `ca, cb, c1` hit by `h` contradicts `partsHit ≤ 2`!
            have hrem := countP_remove_two
              (fun c => (List.finRange n').any (fun x => inst.inc h x && (p x == c)))
              (noDup_finRange n') (mem_finRange ca) (mem_finRange cb) hneab
            have hpos_rem : 1 ≤ (List.finRange n').countP (fun c =>
                ((c != ca) && (c != cb)) &&
                (List.finRange n').any (fun x => inst.inc h x && (p x == c))) :=
              (countP_pos_iff _ _).mpr ⟨c1, mem_finRange c1, by
                rw [bne_eq_true_of_ne hca_ne1.symm, bne_eq_true_of_ne hcb_ne1.symm, hc1_hit]; rfl⟩
            rw [hca_hit, hcb_hit] at hrem
            have hle2 : partsHit inst.inc p h ≤ 2 := hcard ▸ partsHit_le_card inst.inc p h
            unfold partsHit at hle2
            unfold b2n at hrem; simp at hrem
            omega
        dsimp only
        rw [hT0, hQ, hnoV1, hcrT]
        change a ≤ _ + b2n true + b2n ((true && !false) && true)
        unfold b2n; simp; omega
  -- Combine `hLHS_ge`, `hVert_le`, `hEdge_le`, and `deg_t0_eq'`
  have hLHS_split : sumFin n' (fun c => if isPartRep p c && (c != c1) then
        atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c) else 0) =
      sumFin n' (fun c => if isPartRep p c && (c != c1) then
        (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c)) else 0) +
      sumFin n' (fun c => if isPartRep p c && (c != c1) then
        listSum (List.finRange n') (fun v =>
          if partOf p c v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) else 0) := by
    rw [← sumFin_add_pub]
    apply sumFin_congr_pub
    intro c; unfold atomCutSize; cases (isPartRep p c && (c != c1)) <;> simp
  have ht0 := deg_t0_eq' inst
  have hmul : (numParts p - 2) * L + L = (numParts p - 1) * L := by
    calc (numParts p - 2) * L + L = (numParts p - 2) * L + 1 * L := by rw [Nat.one_mul]
      _ = ((numParts p - 2) + 1) * L := (Nat.add_mul _ _ _).symm
      _ = (numParts p - 1) * L := by congr 1; omega
  dsimp only [c1] at hLHS_ge hVert_le hEdge_le hLHS_split
  omega

/-- **Lemma 3.5(2) at `q = 2`:** `bTot inst v1 ≤ eCross1 inst.inc (isH0Plus inst) p`. -/
theorem cut_identity_star_star_q2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    {p : Fin n' → Fin n'} (hq : numParts p = 2) (v1 : Fin n') :
    bTot inst v1 ≤ eCross1 inst.inc (isH0Plus inst) p := by
  let c1 : Fin n' := p v1
  have hc1_rep : isPartRep p c1 = true :=
    List.any_eq_true.mpr ⟨v1, mem_finRange v1, beq_self_eq_true _⟩
  have hskip_count : (List.finRange n').countP (fun c => isPartRep p c && (c != c1)) = 1 := by
    have hrem := countP_remove_one (isPartRep p) (noDup_finRange n') (mem_finRange c1)
    have hcongr : (List.finRange n').countP (fun c => isPartRep p c && (c != c1)) =
        (List.finRange n').countP (fun c => (c != c1) && isPartRep p c) :=
      countP_congr _ (fun c _ => Bool.and_comm _ _)
    rw [hcongr]; rw [hc1_rep] at hrem
    change (List.finRange n').countP (fun c => (c != c1) && isPartRep p c) + 1 = numParts p at hrem
    omega
  have ⟨c2, _, hc2P⟩ := (countP_pos_iff _ _).mp (by omega : 0 < (List.finRange n').countP (fun c => isPartRep p c && (c != c1)))
  have hc2_rep : isPartRep p c2 = true := ((Bool.and_eq_true _ _).mp hc2P).1
  have hc2_ne1 : c2 ≠ c1 := fun heq => by
    have := ((Bool.and_eq_true _ _).mp hc2P).2; rw [heq] at this; simp at this
  have hcut_c2 : L ≤ atomCutSize inst.inc inst.kind inst.b2UsedAt inst.b2FreeAt (partOf p c2) :=
    inst.cut_ge (partOf p c2) (part_nonempty_of_rep hc2_rep)
  have hVert : listSum (List.finRange n') (fun v =>
        if partOf p c2 v then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) +
      bTot inst v1 ≤
      listSum (List.finRange n') (fun v =>
        inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v)) := by
    have hbv1 : bTot inst v1 = listSum (List.finRange n') (fun v =>
        if v == v1 then inst.b2FreeAt v + listSum (List.finRange k) (fun i => inst.b2UsedAt i v) else 0) := by
      rw [listSum_single_pub (noDup_finRange n') (mem_finRange v1)]
      unfold bTot ChildAtomInstance.bUsed; omega
    rw [hbv1, ← listSum_add_pub]
    apply listSum_le_pub
    intro v _
    cases hv1 : (v == v1)
    · cases partOf p c2 v <;> simp
    · have heq : v = v1 := beq_iff_eq.mp hv1
      subst heq
      have hptF : partOf p c2 v = false := by
        unfold partOf
        cases h' : (p v == c2)
        · rfl
        · exact absurd (beq_iff_eq.mp h').symm hc2_ne1
      rw [hptF]; simp
  have hEdge : (List.finRange M).countP (atomEdgeCrosses inst.inc inst.kind (partOf p c2)) ≤
      eCross1 inst.inc (isH0Plus inst) p +
      (List.finRange M).countP (isT0_3 inst) := by
    unfold eCross1
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
    apply sumFin_le_pub
    intro h
    cases hk : inst.kind h with
    | h0_3 | h0_2 =>
      have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
      rw [hH, Bool.true_and]
      have hle : b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c2) h) ≤ b2n (crossesPart inst.inc p h) := by
        cases hc : atomEdgeCrosses inst.inc inst.kind (partOf p c2) h
        · exact Nat.zero_le _
        · unfold atomEdgeCrosses partOf at hc; rw [hk] at hc
          have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hc
          have ⟨u, hu, hup⟩ := List.any_eq_true.mp h1
          have ⟨hincu, hpu⟩ := (Bool.and_eq_true _ _).mp hup
          have ⟨w, hw, hwp⟩ := List.any_eq_true.mp h2
          have ⟨hincw, hpw⟩ := (Bool.and_eq_true _ _).mp hwp
          have hne : p u ≠ p w := by
            intro heq; rw [← heq, hpu] at hpw; cases hpw
          have hcrT : crossesPart inst.inc p h = true :=
            List.any_eq_true.mpr ⟨u, hu, by
              rw [hincu, Bool.true_and]
              exact List.any_eq_true.mpr ⟨w, hw, by rw [hincw, bne_eq_true_of_ne hne]; rfl⟩⟩
          rw [hcrT]; exact Nat.le_refl 1
      omega
    | i0_3 | qEdge _ =>
      have hT0 : isT0_3 inst h = true := by unfold isT0_3; rw [hk]
      rw [hT0]
      have : b2n (atomEdgeCrosses inst.inc inst.kind (partOf p c2) h) ≤ 1 := by
        unfold b2n; cases atomEdgeCrosses inst.inc inst.kind (partOf p c2) h <;> simp
      have : b2n true = 1 := rfl
      omega
  have ht0 := deg_t0_eq' inst
  unfold atomCutSize at hcut_c2
  omega

/-! ### Dropped-Edge Incidences, `dropMatroidUnion`, Crossing `(‡)`, and Lemma 3.6 -/

def dropInc {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (h : Fin M) (v : Fin n') : Bool :=
  if D h && (v == v1) then false else inst.inc h v

def childInc {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) : Fin k → Fin M → Fin n' → Bool :=
  fun i h v => (isH0Plus inst h || isEi inst i h) && dropInc inst v1 D h v

def dropMatroidUnion {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) : Matroid M :=
  loreaUnionMatroid (childInc inst v1 D)

def IsValidDrop {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) : Prop :=
  ∀ h : Fin M, D h = true → isH0_3 inst h = true ∧ inst.inc h v1 = true

theorem dropInc_eq_of_not_D {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) {h : Fin M} (hD : D h = false) (v : Fin n') :
    dropInc inst v1 D h v = inst.inc h v := by
  unfold dropInc; rw [hD]; rfl

theorem dropInc_eq_of_ne_v1 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (h : Fin M) {v : Fin n'} (hne : v ≠ v1) :
    dropInc inst v1 D h v = inst.inc h v := by
  unfold dropInc
  have hv : (v == v1) = false := by
    cases h' : (v == v1)
    · rfl
    · exact absurd (beq_iff_eq.mp h') hne
  rw [hv, Bool.and_false]; rfl

theorem dropInc_card_of_D {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    {h : Fin M} (hDh : D h = true) :
    setCard (dropInc inst v1 D h) = 2 := by
  have ⟨h3, hv1⟩ := hvalid h hDh
  have hcard3 : setCard (inst.inc h) = 3 := by
    have hc := inst.inc_card h
    unfold isH0_3 at h3
    cases hk : inst.kind h <;> rw [hk] at h3 hc <;> dsimp only at h3 hc <;> first | exact hc | cases h3
  have hrem := countP_remove_one (inst.inc h) (noDup_finRange n') (mem_finRange v1)
  have hcongr : setCard (dropInc inst v1 D h) =
      (List.finRange n').countP (fun v => (v != v1) && inst.inc h v) := by
    unfold setCard dropInc
    apply countP_congr
    intro v _
    rw [hDh, Bool.true_and]
    cases hv : (v == v1) <;> simp [bne, hv]
  rw [hcongr]
  rw [hv1] at hrem
  unfold setCard at hcard3; unfold b2n at hrem; simp at hrem
  omega

/-- Pointwise drop loss: dropping `v1` from a 3-edge lowers `cut(h)` by at most `2`. -/
theorem drop_partsHit_loss {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (p : Fin n' → Fin n') {h : Fin M} (hDh : D h = true) :
    (if crossesPart inst.inc p h then partsHit inst.inc p h else 0) ≤
    (if crossesPart (dropInc inst v1 D) p h then partsHit (dropInc inst v1 D) p h else 0) + 2 := by
  have ⟨h3, _⟩ := hvalid h hDh
  have hcard3 : setCard (inst.inc h) = 3 := by
    have hc := inst.inc_card h
    unfold isH0_3 at h3
    cases hk : inst.kind h <;> rw [hk] at h3 hc <;> dsimp only at h3 hc <;> first | exact hc | cases h3
  have hle3 : partsHit inst.inc p h ≤ 3 := hcard3 ▸ partsHit_le_card inst.inc p h
  cases hcr : crossesPart inst.inc p h
  · simp
  · simp only [↓reduceIte]
    cases Nat.lt_or_ge (partsHit inst.inc p h) 3 with
    | inl hlt3 => omega
    | inr hge3 =>
      -- `partsHit inst.inc p h = 3`: at least 2 parts `≠ p v1` are still hit after deleting `v1`!
      have hrem := countP_remove_one
        (fun c => (List.finRange n').any (fun x => inst.inc h x && (p x == c)))
        (noDup_finRange n') (mem_finRange (p v1))
      have hle_drop : (List.finRange n').countP (fun c =>
            (c != p v1) && (List.finRange n').any (fun x => inst.inc h x && (p x == c))) ≤
          partsHit (dropInc inst v1 D) p h := by
        unfold partsHit
        apply countP_le_of_imp
        intro c hc
        have ⟨hneB, hany⟩ := (Bool.and_eq_true _ _).mp hc
        have ⟨x, hx, hxp⟩ := List.any_eq_true.mp hany
        have ⟨hincx, hpx⟩ := (Bool.and_eq_true _ _).mp hxp
        have hxv1 : x ≠ v1 := by
          intro heq
          rw [heq] at hpx
          have hcc : c = p v1 := (beq_iff_eq.mp hpx).symm
          rw [hcc] at hneB; simp at hneB
        exact List.any_eq_true.mpr ⟨x, hx, by
          rw [dropInc_eq_of_ne_v1 inst v1 D h hxv1, hincx, hpx]; rfl⟩
      have hb1 : b2n ((List.finRange n').any (fun x => inst.inc h x && (p x == p v1))) ≤ 1 := by
        unfold b2n; cases (List.finRange n').any _ <;> simp
      have hge2_drop : 2 ≤ partsHit (dropInc inst v1 D) p h := by
        unfold partsHit at hge3; omega
      have hcr_drop : crossesPart (dropInc inst v1 D) p h = true :=
        (crossesPart_iff_two_le_partsHit _ p h).mpr hge2_drop
      rw [hcr_drop]; simp only [↓reduceIte]; omega

/-- **Crossing Inequality `(‡)` at `q = 2`:**
    `L + 1 ≤ 2 * eCross1 (dropInc inst v1 D) (isH0Plus inst) p + eCross1 inst.inc (isQ inst) p + 2 * setCard D`. -/
theorem drop_crossing_ineq_q2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hn' : 3 ≤ n') (v1 : Fin n') (D : Fin M → Bool) (_hvalid : IsValidDrop inst v1 D)
    {p : Fin n' → Fin n'} (hq : numParts p = 2) :
    L + 1 ≤ 2 * eCross1 (dropInc inst v1 D) (isH0Plus inst) p +
      eCross1 inst.inc (isQ inst) p + 2 * setCard D := by
  have hstar := cut_identity_star_q2 inst hn' hq
  rw [cutSumH0Plus_eq_partsHit] at hstar
  have hle : sumFin M (fun h => if isH0Plus inst h && crossesPart inst.inc p h then partsHit inst.inc p h else 0) ≤
      2 * eCross1 (dropInc inst v1 D) (isH0Plus inst) p + 2 * setCard D := by
    unfold eCross1 setCard
    rw [← listSum_ite_const_pub _ _ 2, ← listSum_ite_const_pub _ _ 2,
        ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_add_pub]
    apply sumFin_le_pub
    intro h
    have hle2 : partsHit inst.inc p h ≤ 2 := hq ▸ partsHit_le_numParts inst.inc p h
    cases hD : D h
    · have hinc_eq : dropInc inst v1 D h = inst.inc h := funext (dropInc_eq_of_not_D inst v1 D hD)
      have hcr_eq : crossesPart (dropInc inst v1 D) p h = crossesPart inst.inc p h := by
        unfold crossesPart; simp only [hinc_eq]
      rw [hcr_eq]
      cases (isH0Plus inst h && crossesPart inst.inc p h) <;> simp <;> omega
    · cases (isH0Plus inst h && crossesPart inst.inc p h) <;> simp <;> omega
  omega

/-- **Crossing Inequality `(‡)` for All `q ≥ 2`:**
    `(q - 1) * L ≤ 3 * eCross1(H0_3 \ D) + 2 * eCross1(H0_2 ⊔ I0_3 ⊔ D) + eCross1(Q) + 2 * |D|`. -/
theorem drop_crossing_ineq_ge2 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    {p : Fin n' → Fin n'} (hq : 2 ≤ numParts p) :
    (numParts p - 1) * L ≤
      3 * eCross1 (dropInc inst v1 D) (fun h => isH0_3 inst h && !D h) p +
      2 * eCross1 (dropInc inst v1 D) (fun h => isH0_2 inst h || isI0_3 inst h || D h) p +
      eCross1 inst.inc (isQ inst) p + 2 * setCard D := by
  have hstar := cut_identity_star_ge2 inst hq
  rw [cutSumH0Plus_eq_partsHit] at hstar
  have hle : sumFin M (fun h => if isH0Plus inst h && crossesPart inst.inc p h then partsHit inst.inc p h else 0) ≤
      3 * eCross1 (dropInc inst v1 D) (fun h => isH0_3 inst h && !D h) p +
      2 * eCross1 (dropInc inst v1 D) (fun h => isH0_2 inst h || isI0_3 inst h || D h) p +
      2 * setCard D := by
    unfold eCross1 setCard
    rw [← listSum_ite_const_pub _ _ 3, ← listSum_ite_const_pub _ _ 2, ← listSum_ite_const_pub _ _ 2,
        ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_add_pub, ← sumFin_add_pub]
    apply sumFin_le_pub
    intro h
    cases hD : D h
    · have hinc_eq : dropInc inst v1 D h = inst.inc h := funext (dropInc_eq_of_not_D inst v1 D hD)
      have hcr_eq : crossesPart (dropInc inst v1 D) p h = crossesPart inst.inc p h := by
        unfold crossesPart; simp only [hinc_eq]
      rw [hcr_eq]
      have hcard := inst.inc_card h
      have hph := partsHit_le_card inst.inc p h
      cases hk : inst.kind h with
      | h0_3 =>
        rw [hk] at hcard; dsimp only at hcard
        have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
        have h3 : isH0_3 inst h = true := by unfold isH0_3; rw [hk]
        simp only [hH, h3, hD]; cases crossesPart inst.inc p h <;> simp <;> omega
      | h0_2 =>
        rw [hk] at hcard; dsimp only at hcard
        have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
        have h2 : isH0_2 inst h = true := by unfold isH0_2; rw [hk]
        have h3 : isH0_3 inst h = false := by unfold isH0_3; rw [hk]
        simp only [hH, h2, h3, hD]; cases crossesPart inst.inc p h <;> simp <;> omega
      | i0_3 =>
        rw [hk] at hcard; dsimp only at hcard
        have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk]; rfl
        have hi : isI0_3 inst h = true := by unfold isI0_3; rw [hk]
        have h3 : isH0_3 inst h = false := by unfold isH0_3; rw [hk]
        simp only [hH, hi, h3, hD]; cases crossesPart inst.inc p h <;> simp <;> omega
      | qEdge _ =>
        have hH : isH0Plus inst h = false := by unfold isH0Plus; rw [hk]; rfl
        simp only [hH]; simp
    · have ⟨h3, _⟩ := hvalid h hD
      have hH : isH0Plus inst h = true := by
        unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
        cases hk : inst.kind h <;> rw [hk] at h3 <;> dsimp only at h3 ⊢ <;> first | cases h3 | rfl
      have hloss := drop_partsHit_loss inst v1 D hvalid p hD
      have hcard_d := dropInc_card_of_D inst v1 D hvalid hD
      have hph_d : partsHit (dropInc inst v1 D) p h ≤ 2 := hcard_d ▸ partsHit_le_card _ p h
      simp only [hH, hD, Bool.true_and]
      cases h1 : crossesPart inst.inc p h <;> cases h2 : crossesPart (dropInc inst v1 D) p h <;> simp [h1, h2] at hloss ⊢ <;> omega
  omega

theorem drop_q2_loss {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (p : Fin n' → Fin n') :
    eCross1 inst.inc (isH0Plus inst) p ≤
      eCross1 (dropInc inst v1 D) (isH0Plus inst) p + setCard D := by
  unfold eCross1 setCard
  rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
  apply sumFin_le_pub
  intro h
  cases hD : D h
  · have hinc_eq : dropInc inst v1 D h = inst.inc h := funext (dropInc_eq_of_not_D inst v1 D hD)
    have hcr_eq : crossesPart (dropInc inst v1 D) p h = crossesPart inst.inc p h := by
      unfold crossesPart; simp only [hinc_eq]
    rw [hcr_eq]; simp [b2n]
  · unfold b2n; cases (isH0Plus inst h && crossesPart inst.inc p h) <;> simp

/-- Exact characterization of `crossesAny (childInc inst v1 D) P h`. -/
theorem crossesAny_childInc_eq {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (_hk : 0 < k) (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (P : Fin k → Fin n' → Fin n') (h : Fin M) :
    crossesAny (childInc inst v1 D) P h =
      match inst.kind h with
      | .qEdge i => crossesPart inst.inc (P i) h
      | _ => crossesPart (dropInc inst v1 D) (meetPart P) h := by
  have hcr_inc_eq : ∀ (i : Fin k) (p : Fin n' → Fin n'),
      crossesPart (childInc inst v1 D i) p h =
      ((isH0Plus inst h || isEi inst i h) && crossesPart (dropInc inst v1 D) p h) := by
    intro i p
    cases hb : (isH0Plus inst h || isEi inst i h)
    · have hch : childInc inst v1 D i h = fun _ => false := by
        funext v; unfold childInc; rw [hb]; rfl
      unfold crossesPart; simp only [hch, Bool.false_and, list_any_false]
    · have hch : childInc inst v1 D i h = dropInc inst v1 D h := by
        funext v; unfold childInc; rw [hb]; rfl
      unfold crossesPart; simp only [hch, Bool.true_and]
  cases hkd : inst.kind h with
  | qEdge j =>
    dsimp only
    have hDfalse : D h = false := by
      cases hDh : D h
      · rfl
      · have h3 := (hvalid h hDh).1; unfold isH0_3 at h3; rw [hkd] at h3; cases h3
    have hinc_eq : dropInc inst v1 D h = inst.inc h := funext (dropInc_eq_of_not_D inst v1 D hDfalse)
    have hcr_drop : crossesPart (dropInc inst v1 D) (P j) h = crossesPart inst.inc (P j) h := by
      unfold crossesPart; simp only [hinc_eq]
    cases hcj : crossesPart inst.inc (P j) h
    · cases ha : crossesAny (childInc inst v1 D) P h
      · rfl
      · exfalso
        have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
        rw [hcr_inc_eq] at hi
        have ⟨hallow, hcri⟩ := (Bool.and_eq_true _ _).mp hi
        have hij : i = j := by
          unfold isH0Plus isEi at hallow; rw [hkd] at hallow
          simp only [AtomEdgeKind.isH0Plus, Bool.false_or] at hallow
          have heq := beq_iff_eq.mp hallow
          injection heq with hji; exact hji.symm
        rw [hij, hcr_drop, hcj] at hcri; cases hcri
    · refine List.any_eq_true.mpr ⟨j, mem_finRange j, ?_⟩
      rw [hcr_inc_eq, hcr_drop, hcj]
      unfold isEi; rw [hkd, beq_self_eq_true]; simp
  | h0_3 | h0_2 | i0_3 =>
    dsimp only
    have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hkd]; rfl
    cases hcm : crossesPart (dropInc inst v1 D) (meetPart P) h
    · cases ha : crossesAny (childInc inst v1 D) P h
      · rfl
      · exfalso
        have ⟨i, _, hi⟩ := List.any_eq_true.mp ha
        rw [hcr_inc_eq, hH, Bool.true_or, Bool.true_and] at hi
        have ht := (crossesPart_meetPart_iff (dropInc inst v1 D) P h).mpr ⟨i, hi⟩
        rw [ht] at hcm; cases hcm
    · have ⟨i, hi⟩ := (crossesPart_meetPart_iff (dropInc inst v1 D) P h).mp hcm
      refine List.any_eq_true.mpr ⟨i, mem_finRange i, ?_⟩
      rw [hcr_inc_eq, hH, Bool.true_or, Bool.true_and, hi]

/-- Partition-crossing equality when `numParts (P i) = numParts (meetPart P)`. -/
theorem crossesPart_eq_meetPart_of_numParts_eq {n m k : Nat} (inc : Fin m → Fin n → Bool)
    (P : Fin k → Fin n → Fin n) {i : Fin k} (heq : numParts (P i) = numParts (meetPart P))
    (h : Fin m) :
    crossesPart inc (P i) h = crossesPart inc (meetPart P) h := by
  have hiff := coarsens_eq_of_numParts_eq
    (fun x y hxy => (meetPart_eq_iff P x y).mp hxy i) heq
  unfold crossesPart
  have haux : ∀ l : List (Fin n),
      l.any (fun u => inc h u && (List.finRange n).any (fun v => inc h v && (P i u != P i v))) =
      l.any (fun u => inc h u && (List.finRange n).any (fun v => inc h v && (meetPart P u != meetPart P v))) := by
    intro l; induction l with
    | nil => rfl
    | cons u t ih =>
      simp only [List.any_cons, ih]
      congr 1; congr 1
      have haux2 : ∀ l2 : List (Fin n),
          l2.any (fun v => inc h v && (P i u != P i v)) =
          l2.any (fun v => inc h v && (meetPart P u != meetPart P v)) := by
        intro l2; induction l2 with
        | nil => rfl
        | cons v t2 ih2 =>
          simp only [List.any_cons, ih2]
          congr 1; congr 1
          cases h1 : (P i u == P i v)
          · have h2 : (meetPart P u == meetPart P v) = false := by
              cases hm : (meetPart P u == meetPart P v)
              · rfl
              · have := (hiff u v).mpr (beq_iff_eq.mp hm)
                rw [this, beq_self_eq_true] at h1; cases h1
            simp [bne, h1, h2]
          · have := (hiff u v).mp (beq_iff_eq.mp h1)
            simp [bne, h1, this]
      exact haux2 (List.finRange n)
  exact haux (List.finRange n)

/-- Full-rank sufficient criterion for `dropMatroidUnion inst v1 D`:
    if for all `P : Fin k → Fin n' → Fin n'` with `2 ≤ numParts (meetPart P)`,
    `sumFin k (fun i => numParts (P i) - 1) ≤ eCross1 (dropInc) H0Plus (meetPart P) + ∑_i eCross1 inc (isEi i) (P i)`,
    then `(dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1)`. -/
theorem dropMatroidUnion_fullRank_of_part {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 0 < k) (hn' : 1 ≤ n') (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (hpart : ∀ P : Fin k → Fin n' → Fin n', 2 ≤ numParts (meetPart P) →
      sumFin k (fun i => numParts (P i) - 1) ≤
        eCross1 (dropInc inst v1 D) (isH0Plus inst) (meetPart P) +
        sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i))) :
    (dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1) := by
  have hn0 : 0 < n' := by omega
  apply Nat.le_antisymm
  · -- Upper bound `≤ k * (n' - 1)` via 1-part trivial partition
    let trivP : Fin k → Fin n' → Fin n' := fun _ _ => ⟨0, hn0⟩
    have h := loreaUnion_rank_le_dual (childInc inst v1 D) setUniv trivP
    have hnp : ∀ i : Fin k, numParts (trivP i) = 1 := by
      intro i; unfold numParts trivP
      have hcongr : (List.finRange n').countP (fun c => (List.finRange n').any (fun _ => (⟨0, hn0⟩ : Fin n') == c)) =
          (List.finRange n').countP (fun c => c == (⟨0, hn0⟩ : Fin n')) := by
        apply countP_congr; intro c _
        cases hc : (c == (⟨0, hn0⟩ : Fin n'))
        · cases hany : (List.finRange n').any (fun _ => (⟨0, hn0⟩ : Fin n') == c)
          · rfl
          · have ⟨_, _, h0c⟩ := List.any_eq_true.mp hany
            rw [(beq_iff_eq.mp h0c).symm, beq_self_eq_true] at hc; cases hc
        · exact List.any_eq_true.mpr ⟨⟨0, hn0⟩, mem_finRange _, by rw [beq_iff_eq.mp hc, beq_self_eq_true]⟩
      rw [hcongr, countP_finRange_beq]
    have hec : eCross (childInc inst v1 D) setUniv trivP = 0 := by
      unfold eCross crossesAny crossesPart trivP
      apply countP_eq_zero_of_false; intro h
      simp only [bne_self_eq_false, Bool.and_false, list_any_false, setUniv]
    rw [hec, Nat.add_zero] at h
    have hsum : sumFin k (fun i => n' - numParts (trivP i)) = k * (n' - 1) := by
      have h1 : sumFin k (fun i => n' - numParts (trivP i)) = sumFin k (fun _ => n' - 1) :=
        sumFin_congr_pub (fun i => by rw [hnp i])
      rw [h1, sumFin_const_pub, Nat.mul_comm]
    rw [hsum] at h; exact h
  · -- Lower bound `≥ k * (n' - 1)` from `loreaUnion_rank_eq_min_partitions`
    have ⟨P, _, _, hmin⟩ := loreaUnion_rank_eq_min_partitions (childInc inst v1 D) setUniv
    unfold dropMatroidUnion
    rw [← hmin]
    have hsum_id : sumFin k (fun i => n' - numParts (P i)) + sumFin k (fun i => numParts (P i) - 1) =
        k * (n' - 1) := by
      rw [← sumFin_add_pub]
      have hcongr : sumFin k (fun i => (n' - numParts (P i)) + (numParts (P i) - 1)) =
          sumFin k (fun _ => n' - 1) := by
        apply sumFin_congr_pub; intro i
        have hpos := numParts_pos hn0 (P i)
        have hle : numParts (P i) ≤ n' := by
          unfold numParts; have := countP_le_length (isPartRep (P i)) (List.finRange n')
          rw [length_finRange] at this; exact this
        omega
      rw [hcongr, sumFin_const_pub, Nat.mul_comm]
    have hecross_eq : eCross (childInc inst v1 D) setUniv P =
        eCross1 (dropInc inst v1 D) (isH0Plus inst) (meetPart P) +
        sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
      unfold eCross eCross1 setUniv
      rw [← sumFin_b2n_pub, ← sumFin_b2n_pub]
      have hsumQ : sumFin k (fun i => (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (P i) h)) =
          sumFin M (fun h => sumFin k (fun i => b2n (isEi inst i h && crossesPart inst.inc (P i) h))) := by
        rw [sumFin_eq_listSum, sumFin_eq_listSum]
        have h1 : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (P i) h)) =
            listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n (isEi inst i h && crossesPart inst.inc (P i) h))) :=
          listSum_congr_pub _ (fun i _ => (listSum_b2n_pub _ _).symm)
        rw [h1, listSum_swap_pub]
        exact listSum_congr_pub _ (fun h _ => (sumFin_eq_listSum _).symm)
      rw [hsumQ, ← sumFin_add_pub]
      apply sumFin_congr_pub
      intro h
      rw [Bool.true_and, crossesAny_childInc_eq inst hk v1 D hvalid P h]
      cases hkd : inst.kind h with
      | h0_3 | h0_2 | i0_3 =>
        dsimp only
        have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hkd]; rfl
        have hz : sumFin k (fun i => b2n (isEi inst i h && crossesPart inst.inc (P i) h)) = 0 := by
          rw [sumFin_eq_listSum]
          refine Eq.trans (listSum_congr_pub (g := fun _ => 0) (List.finRange k) ?_) (listSum_zero_pub (List.finRange k))
          intro i _
          unfold isEi; rw [hkd, atomEdgeKind_beq_qEdge_iff]; rfl
        rw [hH, Bool.true_and, hz, Nat.add_zero]
      | qEdge j =>
        dsimp only
        have hH : isH0Plus inst h = false := by unfold isH0Plus; rw [hkd]; rfl
        have h1 : sumFin k (fun i => b2n (isEi inst i h && crossesPart inst.inc (P i) h)) =
            b2n (crossesPart inst.inc (P j) h) := by
          have hcongr : sumFin k (fun i => b2n (isEi inst i h && crossesPart inst.inc (P i) h)) =
              sumFin k (fun i => if i == j then b2n (crossesPart inst.inc (P i) h) else 0) := by
            apply sumFin_congr_pub; intro i
            unfold isEi; rw [hkd, atomEdgeKind_beq_qEdge_iff]; dsimp only
            cases hij : (i == j)
            · have hji : (j == i) = false := by
                cases h' : (j == i)
                · rfl
                · rw [beq_iff_eq.mp h', beq_self_eq_true] at hij; cases hij
              rw [hji]; rfl
            · rw [beq_iff_eq.mp hij, beq_self_eq_true]; simp
          rw [hcongr, sumFin_single_pub]
        rw [hH, Bool.false_and, h1]
        exact (Nat.zero_add _).symm
    cases Nat.lt_or_ge (numParts (meetPart P)) 2 with
    | inl hlt2 =>
      have hzero : sumFin k (fun i => numParts (P i) - 1) = 0 := by
        rw [sumFin_eq_listSum]
        refine Eq.trans (listSum_congr_pub (g := fun _ => 0) (List.finRange k) ?_) (listSum_zero_pub (List.finRange k))
        intro i _
        have hle := numParts_le_meetPart P i
        omega
      omega
    | inr hge2 =>
      have hp := hpart P hge2
      rw [hecross_eq]; omega

/-- **Lemma 3.6 (`standard_union_full_rank`):** For all `3 ≤ k`, `4 * k ≤ L`, `3 ≤ n'`,
    the standard Lorea matroid union `M*` has full rank `k * (n' - 1)`. -/
theorem standard_union_full_rank {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 3 ≤ k) (hL : 4 * k ≤ L) (hn' : 3 ≤ n') (v1 : Fin n') :
    (dropMatroidUnion inst v1 setEmpty).rank setUniv = k * (n' - 1) := by
  have hvalid : IsValidDrop inst v1 setEmpty := fun _ h => by cases h
  apply dropMatroidUnion_fullRank_of_part inst (by omega) (by omega) v1 setEmpty hvalid
  intro P hq
  let q := numParts (meetPart P)
  change 2 ≤ q at hq
  let J : Fin k → Bool := fun i => decide (numParts (P i) < q)
  have hparts_le : sumFin k (fun i => numParts (P i) - 1) + setCard J ≤ k * (q - 1) := by
    unfold setCard
    rw [← sumFin_b2n_pub, ← sumFin_add_pub]
    have hle : sumFin k (fun i => (numParts (P i) - 1) + b2n (J i)) ≤ sumFin k (fun _ => q - 1) := by
      apply sumFin_le_pub; intro i
      have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
      unfold J b2n
      cases hlt : decide (numParts (P i) < q)
      · simp; omega
      · have : numParts (P i) < q := of_decide_eq_true hlt
        simp; omega
    rw [sumFin_const_pub, Nat.mul_comm] at hle
    exact hle
  -- `eCross1 (dropInc ... setEmpty)` equals `eCross1 inst.inc`
  have hdrop_id : eCross1 (dropInc inst v1 setEmpty) (isH0Plus inst) (meetPart P) =
      eCross1 inst.inc (isH0Plus inst) (meetPart P) := by
    have hinc_eq : dropInc inst v1 setEmpty = inst.inc := by
      funext h v; exact dropInc_eq_of_not_D inst v1 setEmpty rfl v
    rw [hinc_eq]
  rw [hdrop_id]
  -- Crossing sum of `Q` over `i ∉ J`
  have hQ_notJ : sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) ≤
      sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
    apply sumFin_le_pub; intro i
    cases hJi : J i
    · simp only [Bool.not_false, ↓reduceIte]
      have hnotlt : ¬ (numParts (P i) < q) := fun hlt => by
        have ht : J i = true := decide_eq_true hlt
        rw [ht] at hJi; cases hJi
      have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
      have heq : numParts (P i) = numParts (meetPart P) := by change numParts (P i) = q; omega
      unfold eCross1
      have hcongr : (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (meetPart P) h) =
          (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (P i) h) :=
        countP_congr _ (fun h _ => by rw [crossesPart_eq_meetPart_of_numParts_eq inst.inc P heq h])
      rw [hcongr]; exact Nat.le_refl _
    · exact Nat.zero_le _
  have hQ_tot : sumFin k (fun i => eCross1 inst.inc (isEi inst i) (meetPart P)) =
      eCross1 inst.inc (isQ inst) (meetPart P) := by
    unfold eCross1 isQ isEi
    rw [sumFin_eq_listSum, ← listSum_b2n_pub]
    have h1 : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => (inst.kind h == .qEdge i) && crossesPart inst.inc (meetPart P) h)) =
        listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n ((inst.kind h == .qEdge i) && crossesPart inst.inc (meetPart P) h))) :=
      listSum_congr_pub _ (fun i _ => (listSum_b2n_pub _ _).symm)
    rw [h1, listSum_swap_pub]
    apply listSum_congr_pub; intro h _
    rw [listSum_b2n_pub]
    cases hkd : inst.kind h with
    | h0_3 | h0_2 | i0_3 =>
      simp only [AtomEdgeKind.isQEdge, Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte]
      exact countP_eq_zero_of_false _ (fun i => by rw [atomEdgeKind_beq_qEdge_iff]; rfl) _
    | qEdge j =>
      simp only [AtomEdgeKind.isQEdge, Bool.true_and]
      cases hcr : crossesPart inst.inc (meetPart P) h
      · simp only [Bool.and_false, b2n, Bool.false_eq_true, ↓reduceIte]
        exact countP_eq_zero_of_false _ (fun _ => rfl) _
      · simp only [Bool.and_true, b2n, ↓reduceIte]
        have hcongr : (List.finRange k).countP (fun i => AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i) =
            (List.finRange k).countP (fun i => i == j) := by
          apply countP_congr; intro i _
          rw [atomEdgeKind_beq_qEdge_iff]; dsimp only
          cases hij : (i == j)
          · cases hji : (j == i)
            · rfl
            · rw [beq_iff_eq.mp hji, beq_self_eq_true] at hij; cases hij
          · rw [beq_iff_eq.mp hij, beq_self_eq_true]
        rw [hcongr, countP_finRange_beq]
  -- Check `|J| = 0` vs `|J| ≥ 1`
  cases Nat.eq_zero_or_pos (setCard J) with
  | inl hJ0 =>
    have hJall : ∀ i : Fin k, J i = false := (setCard_eq_zero_iff J).mp hJ0
    have hQeq : eCross1 inst.inc (isQ inst) (meetPart P) ≤ sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
      rw [← hQ_tot]
      have hcongr : sumFin k (fun i => eCross1 inst.inc (isEi inst i) (meetPart P)) =
          sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) :=
        sumFin_congr_pub (fun i => by rw [hJall i]; rfl)
      rw [hcongr]; exact hQ_notJ
    cases Nat.eq_or_lt_of_le hq with
    | inl hq2 =>
      have hq2' : q = 2 := hq2.symm
      rw [hq2'] at hparts_le; simp only [Nat.reduceSub, Nat.mul_one] at hparts_le
      have hcr := drop_crossing_ineq_q2 inst hn' v1 setEmpty hvalid hq2'
      rw [setCard_setEmpty] at hcr
      have hinc_eq : dropInc inst v1 setEmpty = inst.inc := by
        funext h v; exact dropInc_eq_of_not_D inst v1 setEmpty rfl v
      rw [hinc_eq] at hcr
      omega
    | inr hq3 =>
      have hcr := drop_crossing_ineq_ge2 inst v1 setEmpty hvalid hq
      rw [setCard_setEmpty] at hcr
      have hinc_eq : dropInc inst v1 setEmpty = inst.inc := by
        funext h v; exact dropInc_eq_of_not_D inst v1 setEmpty rfl v
      rw [hinc_eq] at hcr
      change (q - 1) * L ≤ _ at hcr
      have h3le : 3 * eCross1 inst.inc (fun h => isH0_3 inst h && !setEmpty h) (meetPart P) +
          2 * eCross1 inst.inc (fun h => isH0_2 inst h || isI0_3 inst h || setEmpty h) (meetPart P) ≤
          3 * eCross1 inst.inc (isH0Plus inst) (meetPart P) := by
        unfold eCross1
        rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub,
            sumFin_eq_listSum, sumFin_eq_listSum, sumFin_eq_listSum,
            ← listSum_mul_left_pub, ← listSum_mul_left_pub, ← listSum_mul_left_pub, ← listSum_add_pub]
        apply listSum_le_pub; intro h _
        dsimp only
        unfold isH0_3 isH0_2 isI0_3 isH0Plus setEmpty AtomEdgeKind.isH0Plus
        cases inst.kind h <;> cases crossesPart inst.inc (meetPart P) h <;> simp [b2n]
      have h3L : 3 * (k * (q - 1)) ≤ (q - 1) * L := by
        calc 3 * (k * (q - 1)) = (q - 1) * (3 * k) := by
              rw [Nat.mul_comm k (q - 1), ← Nat.mul_assoc, Nat.mul_comm 3 (q - 1), Nat.mul_assoc]
          _ ≤ (q - 1) * L := Nat.mul_le_mul_left (q - 1) (by omega)
      omega
  | inr hJpos =>
    -- Partition `{i : !J i}` into `J0` (`eCross = 0`) and `J1` (`eCross ≥ 1`)
    let J0 : Fin k → Bool := fun i => !J i && decide (eCross1 inst.inc (isEi inst i) (meetPart P) = 0)
    let J1 : Fin k → Bool := fun i => !J i && decide (0 < eCross1 inst.inc (isEi inst i) (meetPart P))
    have hJ01_sum : setCard J0 + setCard J1 + setCard J = k := by
      unfold setCard
      rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub, ← sumFin_add_pub]
      have hcongr : sumFin k (fun i => b2n (J0 i) + b2n (J1 i) + b2n (J i)) = sumFin k (fun _ => 1) := by
        apply sumFin_congr_pub; intro i
        unfold J0 J1 b2n
        cases J i
        · cases Nat.eq_zero_or_pos (eCross1 inst.inc (isEi inst i) (meetPart P)) with
          | inl h0 => simp [h0]
          | inr hp =>
            have hne : eCross1 inst.inc (isEi inst i) (meetPart P) ≠ 0 := by omega
            rw [decide_eq_false hne, decide_eq_true hp]; rfl
        · simp
      rw [hcongr, sumFin_const_pub, Nat.one_mul]
    have hJ1_le_QnotJ : setCard J1 ≤ sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) := by
      unfold setCard; rw [← sumFin_b2n_pub]
      apply sumFin_le_pub; intro i
      unfold J1 b2n
      cases J i
      · cases hpos : decide (0 < eCross1 inst.inc (isEi inst i) (meetPart P))
        · simp
        · have := of_decide_eq_true hpos; simp; omega
      · simp
    have hQ_ub : eCross1 inst.inc (isQ inst) (meetPart P) + setCard J0 ≤ L - (k - 2) := by
      have hglob := global_balance_star0 inst
      rw [← color_sum_eq_global inst] at hglob
      rw [← hQ_tot]
      unfold setCard; rw [← sumFin_b2n_pub, ← sumFin_add_pub]
      apply Nat.le_trans _ hglob
      apply sumFin_le_pub; intro i
      have hpos_i := inst.color_used_pos i
      have hcr_le : eCross1 inst.inc (isEi inst i) (meetPart P) ≤ (List.finRange M).countP (isEi inst i) := by
        unfold eCross1; exact countP_le_of_imp _ _ (fun h hh => ((Bool.and_eq_true _ _).mp hh).1) _
      unfold J0 b2n
      cases hJ0i : (!J i && decide (eCross1 inst.inc (isEi inst i) (meetPart P) = 0))
      · simp; omega
      · have h0 : eCross1 inst.inc (isEi inst i) (meetPart P) = 0 :=
          of_decide_eq_true ((Bool.and_eq_true _ _).mp hJ0i).2
        rw [h0]; simp only [↓reduceIte, Nat.zero_add]
        rw [sumFin_eq_listSum]; exact hpos_i
    cases Nat.eq_or_lt_of_le hq with
    | inl hq2 =>
      have hq2' : q = 2 := hq2.symm
      rw [hq2'] at hparts_le; simp only [Nat.reduceSub, Nat.mul_one] at hparts_le
      have hcr := drop_crossing_ineq_q2 inst hn' v1 setEmpty hvalid hq2'
      rw [setCard_setEmpty] at hcr
      have hinc_eq : dropInc inst v1 setEmpty = inst.inc := by
        funext h v; exact dropInc_eq_of_not_D inst v1 setEmpty rfl v
      rw [hinc_eq] at hcr
      omega
    | inr hq3 =>
      have hcr := drop_crossing_ineq_ge2 inst v1 setEmpty hvalid hq
      rw [setCard_setEmpty] at hcr
      have hinc_eq : dropInc inst v1 setEmpty = inst.inc := by
        funext h v; exact dropInc_eq_of_not_D inst v1 setEmpty rfl v
      rw [hinc_eq] at hcr
      change (q - 1) * L ≤ _ at hcr
      have h3le : 3 * eCross1 inst.inc (fun h => isH0_3 inst h && !setEmpty h) (meetPart P) +
          2 * eCross1 inst.inc (fun h => isH0_2 inst h || isI0_3 inst h || setEmpty h) (meetPart P) ≤
          3 * eCross1 inst.inc (isH0Plus inst) (meetPart P) := by
        unfold eCross1
        rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub,
            sumFin_eq_listSum, sumFin_eq_listSum, sumFin_eq_listSum,
            ← listSum_mul_left_pub, ← listSum_mul_left_pub, ← listSum_mul_left_pub, ← listSum_add_pub]
        apply listSum_le_pub; intro h _
        dsimp only
        unfold isH0_3 isH0_2 isI0_3 isH0Plus setEmpty AtomEdgeKind.isH0Plus
        cases inst.kind h <;> cases crossesPart inst.inc (meetPart P) h <;> simp [b2n]
      have hql : (q - 2) * L + L = (q - 1) * L := by
        calc (q - 2) * L + L = (q - 2) * L + 1 * L := by rw [Nat.one_mul]
          _ = ((q - 2) + 1) * L := (Nat.add_mul _ _ _).symm
          _ = (q - 1) * L := by congr 1; omega
      have hq3_mul : 3 * (k * (q - 1)) ≤ (q - 2) * L + 2 * k := by
        have h1 : (q - 2) * (4 * k) ≤ (q - 2) * L := Nat.mul_le_mul_left (q - 2) hL
        have h2 : (q - 2) * (4 * k) = 4 * (k * (q - 3)) + 4 * k := by
          have : q - 2 = (q - 3) + 1 := by omega
          rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm (q - 3) (4 * k), Nat.mul_assoc, Nat.mul_comm k (q - 3)]
        have h3 : 3 * (k * (q - 1)) = 3 * (k * (q - 3)) + 6 * k := by
          have : q - 1 = (q - 3) + 2 := by omega
          rw [this, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 2]; omega
        omega
      omega

/-! ### Standard Weights `stdWeight`, Polymatroid Deficit, and Lemma 3.7 Gluing -/

/-- Standard weight vector `z̃ = (3k/L, 2k/L, k/L)` on `(H0_3 \ D, H0_2 ⊔ I0_3 ⊔ D, Q)`. -/
def stdWeight {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (D : Fin M → Bool) (h : Fin M) : Q :=
  if isH0_3 inst h && !D h then Q.ofNat (3 * k) / Q.ofNat L
  else if isH0Plus inst h then Q.ofNat (2 * k) / Q.ofNat L
  else Q.ofNat k / Q.ofNat L

/-- Scaled integer numerator `L * stdWeight inst D h ∈ {k, 2k, 3k}`. -/
def stdWeightNum {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (D : Fin M → Bool) (h : Fin M) : Nat :=
  if isH0_3 inst h && !D h then 3 * k
  else if isH0Plus inst h then 2 * k
  else k

theorem stdWeight_eq_div {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (D : Fin M → Bool) (h : Fin M) :
    stdWeight inst D h = Q.ofNat (stdWeightNum inst D h) / Q.ofNat L := by
  unfold stdWeight stdWeightNum
  split
  · rfl
  · split <;> rfl

def dropDeficitNum {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (D : Fin M → Bool) : Nat :=
  natMax (2 * k * setCard D) (k * (2 * setCard D + Ctot inst) - L)

def childEdgeWeight {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (h : Fin M) (v : Fin n') : Nat :=
  if isH0Plus inst h && dropInc inst v1 D h v then 2
  else if isQ inst h && inst.inc h v then 1 else 0

/-- Polymatroid deficit & base extension for `dropMatroidUnion inst v1 D` at `stdWeight inst D`:
    returns `y1 ≤ z` in `P_indep` extended to `y ∈ P_base` with `L * ∑(y - y1) ≤ dropDeficitNum inst D`. -/
theorem dropMatroidUnion_deficit_and_base {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 3 ≤ k) (hL : 4 * k ≤ L) (hn' : 3 ≤ n')
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (hrank : (dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1)) :
    ∃ y1 y : Fin M → Q,
      InIndepPolytope (dropMatroidUnion inst v1 D) y1 ∧
      InBasePolytope (dropMatroidUnion inst v1 D) y ∧
      (∀ h : Fin M, y1 h ≤ stdWeight inst D h) ∧
      (∀ h : Fin M, y1 h ≤ y h) ∧
      sumFinQ M (fun h => y h - y1 h) ≤ Q.ofNat (dropDeficitNum inst D) / Q.ofNat L := by
  let d := setCard D
  let defNum := dropDeficitNum inst D
  have hn0 : 0 < n' := by omega
  have hLpos : 0 < L := by omega
  have hLposQ : (0 : Q) < Q.ofNat L := Q.ofNat_pos hLpos
  let z := stdWeight inst D
  have hz0 : ∀ h : Fin M, (0 : Q) ≤ z h := fun h => by
    unfold z; rw [stdWeight_eq_div]
    exact Q.div_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)
  have hz1 : ∀ h : Fin M, z h ≤ (1 : Q) := fun h => by
    unfold z; rw [stdWeight_eq_div, Q.div_le_iff hLposQ, Q.one_mul]
    apply Q.ofNat_le_ofNat.mpr
    unfold stdWeightNum
    split
    · omega
    · split <;> omega
  have ⟨y1, P, hy1_ind, hy1_le_z, _, _, hy1_lb⟩ :=
    loreaUnion_polymatroid_bound (childInc inst v1 D) z hz0 hz1
  have ⟨y, hy_base, hy1_le_y, hy_diff⟩ :=
    polymatroid_base_extend (dropMatroidUnion inst v1 D) hy1_ind
  refine ⟨y1, y, hy1_ind, hy_base, hy1_le_z, hy1_le_y, ?_⟩
  rw [hy_diff, hrank]
  -- Goal: `Q.ofNat (k * (n' - 1)) - sumFinQ M y1 ≤ Q.ofNat defNum / Q.ofNat L`
  -- Suffices: `Q.ofNat (k * (n' - 1)) ≤ sumFinQ M y1 + Q.ofNat defNum / Q.ofNat L`
  suffices hgoal : Q.ofNat (k * (n' - 1)) ≤
      Q.ofNat (sumFin k (fun i => n' - numParts (P i))) +
      sumSubsetQ z (crossesAny (childInc inst v1 D) P) +
      Q.ofNat defNum / Q.ofNat L by
    have h1 : Q.ofNat (k * (n' - 1)) ≤ sumFinQ M y1 + Q.ofNat defNum / Q.ofNat L :=
      Q.le_trans hgoal (Q.add_le_add_right hy1_lb _)
    have h2 := Q.add_le_add_right h1 (-sumFinQ M y1)
    rw [← Q.sub_eq_add_neg, Q.add_comm (sumFinQ M y1), Q.add_assoc,
        Q.add_neg_cancel, Q.add_zero] at h2
    exact h2
  -- Express `sumSubsetQ z (crossesAny ...)` as `Q.ofNat (...) / Q.ofNat L`
  have hsum_z_eq : sumSubsetQ z (crossesAny (childInc inst v1 D) P) =
      Q.ofNat (sumFin M (fun h => if crossesAny (childInc inst v1 D) P h then stdWeightNum inst D h else 0)) /
      Q.ofNat L := by
    unfold sumSubsetQ z
    have h1 : sumFinQ M (fun h => if crossesAny (childInc inst v1 D) P h then stdWeight inst D h else 0) =
        sumFinQ M (fun h => Q.ofNat (if crossesAny (childInc inst v1 D) P h then stdWeightNum inst D h else 0) * Q.inv (Q.ofNat L)) := by
      apply sumFinQ_congr_pub; intro h
      cases crossesAny (childInc inst v1 D) P h
      · simp [Q.ofNat_zero, Q.zero_mul]
      · simp [stdWeight_eq_div, Q.div_eq_mul_inv]
    rw [h1, sumFinQ_mul_right_pub, sumFinQ_ofNat_pub, Q.div_eq_mul_inv]
  rw [hsum_z_eq]
  -- Reduce to pure `Nat`: `(sumFin k (numParts (P i) - 1)) * L ≤ sumFin M (...) + defNum`
  have hsum_id : sumFin k (fun i => n' - numParts (P i)) + sumFin k (fun i => numParts (P i) - 1) =
      k * (n' - 1) := by
    rw [← sumFin_add_pub]
    have hcongr : sumFin k (fun i => (n' - numParts (P i)) + (numParts (P i) - 1)) =
        sumFin k (fun _ => n' - 1) := by
      apply sumFin_congr_pub; intro i
      have hpos := numParts_pos hn0 (P i)
      have hle : numParts (P i) ≤ n' := by
        unfold numParts; have := countP_le_length (isPartRep (P i)) (List.finRange n')
        rw [length_finRange] at this; exact this
      omega
    rw [hcongr, sumFin_const_pub, Nat.mul_comm]
  suffices hnat : sumFin k (fun i => numParts (P i) - 1) * L ≤
      sumFin M (fun h => if crossesAny (childInc inst v1 D) P h then stdWeightNum inst D h else 0) + defNum by
    have h1 : Q.ofNat (sumFin k (fun i => numParts (P i) - 1)) ≤
        Q.ofNat (sumFin M (fun h => if crossesAny (childInc inst v1 D) P h then stdWeightNum inst D h else 0)) / Q.ofNat L +
        Q.ofNat defNum / Q.ofNat L := by
      rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.right_distrib, ← Q.ofNat_add,
          ← Q.div_eq_mul_inv, Q.le_div_iff hLposQ, ← Q.ofNat_mul]
      exact Q.ofNat_le_ofNat.mpr hnat
    have h2 := Q.add_le_add_left h1 (Q.ofNat (sumFin k (fun i => n' - numParts (P i))))
    rw [← Q.ofNat_add, hsum_id, ← Q.add_assoc] at h2
    exact h2
  -- Prove the pure `Nat` deficit bound `hnat` from `(‡)`!
  let q := numParts (meetPart P)
  cases Nat.lt_or_ge q 2 with
  | inl hlt2 =>
    have h0 : sumFin k (fun i => numParts (P i) - 1) = 0 := by
      rw [sumFin_eq_listSum]
      refine Eq.trans (listSum_congr_pub (g := fun _ => 0) (List.finRange k) ?_) (listSum_zero_pub (List.finRange k))
      intro i _
      have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
      omega
    rw [h0, Nat.zero_mul]; exact Nat.zero_le _
  | inr hge2 =>
    let J : Fin k → Bool := fun i => decide (numParts (P i) < q)
    have hparts_le : sumFin k (fun i => numParts (P i) - 1) + setCard J ≤ k * (q - 1) := by
      unfold setCard; rw [← sumFin_b2n_pub, ← sumFin_add_pub]
      have hle : sumFin k (fun i => (numParts (P i) - 1) + b2n (J i)) ≤ sumFin k (fun _ => q - 1) := by
        apply sumFin_le_pub; intro i
        have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
        unfold J b2n
        cases hlt : decide (numParts (P i) < q)
        · simp; omega
        · have := of_decide_eq_true hlt; simp; omega
      rw [sumFin_const_pub, Nat.mul_comm] at hle; exact hle
    -- Decompose `sumFin M (if crossesAny then stdWeightNum else 0)`
    have hcross_ge :
        k * (3 * eCross1 (dropInc inst v1 D) (fun h => isH0_3 inst h && !D h) (meetPart P) +
             2 * eCross1 (dropInc inst v1 D) (fun h => isH0_2 inst h || isI0_3 inst h || D h) (meetPart P) +
             sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0)) ≤
        sumFin M (fun h => if crossesAny (childInc inst v1 D) P h then stdWeightNum inst D h else 0) := by
      have hQ_notJ : sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) ≤
          sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
        apply sumFin_le_pub; intro i
        cases hJi : J i
        · simp only [Bool.not_false, ↓reduceIte]
          have hnotlt : ¬ (numParts (P i) < q) := fun hlt => by
            have ht : J i = true := decide_eq_true hlt; rw [ht] at hJi; cases hJi
          have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
          have heq : numParts (P i) = numParts (meetPart P) := by change numParts (P i) = q; omega
          unfold eCross1
          have hcongr : (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (meetPart P) h) =
              (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (P i) h) :=
            countP_congr _ (fun h _ => by rw [crossesPart_eq_meetPart_of_numParts_eq inst.inc P heq h])
          rw [hcongr]; exact Nat.le_refl _
        · exact Nat.zero_le _
      have hQ_sum : sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) =
          sumFin M (fun h => if isQ inst h && crossesAny (childInc inst v1 D) P h then 1 else 0) := by
        unfold eCross1
        rw [sumFin_eq_listSum, sumFin_eq_listSum]
        have h1 : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (P i) h)) =
            listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n (isEi inst i h && crossesPart inst.inc (P i) h))) :=
          listSum_congr_pub _ (fun i _ => (listSum_b2n_pub _ _).symm)
        rw [h1, listSum_swap_pub]
        apply listSum_congr_pub; intro h _
        rw [crossesAny_childInc_eq inst (by omega) v1 D hvalid P h, listSum_b2n_pub]
        cases hkd : inst.kind h with
        | h0_3 | h0_2 | i0_3 =>
          dsimp only
          unfold isQ isEi; rw [hkd]
          simp only [AtomEdgeKind.isQEdge, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact countP_eq_zero_of_false _ (fun i => by rw [atomEdgeKind_beq_qEdge_iff]; rfl) _
        | qEdge j =>
          dsimp only
          have hQ : isQ inst h = true := by unfold isQ; rw [hkd]; rfl
          rw [hQ, Bool.true_and]
          cases hcj : crossesPart inst.inc (P j) h
          · simp only [Bool.false_eq_true, ↓reduceIte]
            apply countP_eq_zero_of_false; intro i
            unfold isEi; rw [hkd, atomEdgeKind_beq_qEdge_iff]; dsimp only
            cases hji : (j == i)
            · rfl
            · rw [← beq_iff_eq.mp hji, hcj]; rfl
          · simp only [↓reduceIte]
            have hcongr : (List.finRange k).countP (fun i => isEi inst i h && crossesPart inst.inc (P i) h) =
                (List.finRange k).countP (fun i => i == j) := by
              apply countP_congr; intro i _
              unfold isEi; rw [hkd, atomEdgeKind_beq_qEdge_iff]; dsimp only
              cases hij : (i == j)
              · cases hji : (j == i)
                · rfl
                · rw [beq_iff_eq.mp hji, beq_self_eq_true] at hij; cases hij
              · rw [beq_iff_eq.mp hij, beq_self_eq_true, hcj]; rfl
            rw [hcongr, countP_finRange_beq]
      have htot_le :
          k * (3 * eCross1 (dropInc inst v1 D) (fun h => isH0_3 inst h && !D h) (meetPart P) +
               2 * eCross1 (dropInc inst v1 D) (fun h => isH0_2 inst h || isI0_3 inst h || D h) (meetPart P) +
               sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i))) ≤
          sumFin M (fun h => if crossesAny (childInc inst v1 D) P h then stdWeightNum inst D h else 0) := by
        rw [hQ_sum]
        unfold eCross1
        rw [← listSum_ite_const_pub _ _ 3, ← listSum_ite_const_pub _ _ 2,
            ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_add_pub, ← sumFin_add_pub,
            sumFin_eq_listSum, sumFin_eq_listSum, ← listSum_mul_left_pub]
        apply listSum_le_pub; intro h _
        rw [crossesAny_childInc_eq inst (by omega) v1 D hvalid P h]
        cases hkd : inst.kind h
        · simp only [stdWeightNum, isH0_3, isH0_2, isI0_3, isH0Plus, isQ, AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge, hkd]
          cases hD : D h <;> cases crossesPart (dropInc inst v1 D) (meetPart P) h <;> simp <;> omega
        · have hDfalse : D h = false := by
            cases hD : D h
            · rfl
            · have h3 := (hvalid h hD).1; unfold isH0_3 at h3; rw [hkd] at h3; cases h3
          simp only [stdWeightNum, isH0_3, isH0_2, isI0_3, isH0Plus, isQ, AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge, hkd, hDfalse]
          cases crossesPart (dropInc inst v1 D) (meetPart P) h <;> simp <;> omega
        · have hDfalse : D h = false := by
            cases hD : D h
            · rfl
            · have h3 := (hvalid h hD).1; unfold isH0_3 at h3; rw [hkd] at h3; cases h3
          simp only [stdWeightNum, isH0_3, isH0_2, isI0_3, isH0Plus, isQ, AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge, hkd, hDfalse]
          cases crossesPart (dropInc inst v1 D) (meetPart P) h <;> simp <;> omega
        · next j =>
          have hDfalse : D h = false := by
            cases hD : D h
            · rfl
            · have h3 := (hvalid h hD).1; unfold isH0_3 at h3; rw [hkd] at h3; cases h3
          simp only [stdWeightNum, isH0_3, isH0_2, isI0_3, isH0Plus, isQ, AtomEdgeKind.isH0Plus, AtomEdgeKind.isQEdge, hkd, hDfalse]
          have hbool : ∀ b : Bool,
              k * (((if (false && !false && crossesPart (dropInc inst v1 D) (meetPart P) h) = true then 3 else 0) +
                if ((false || false || false) && crossesPart (dropInc inst v1 D) (meetPart P) h) = true then 2 else 0) +
                if (true && b) = true then 1 else 0) ≤
              if b = true then if (false && !false) = true then 3 * k else if false = true then 2 * k else k else 0 := by
            intro b; cases b <;> simp
          exact hbool (crossesPart inst.inc (P j) h)
      exact Nat.le_trans (Nat.mul_le_mul_left k (Nat.add_le_add_left hQ_notJ _)) htot_le
    -- Apply `(‡)` (`drop_crossing_ineq_ge2`)
    have hcr := drop_crossing_ineq_ge2 inst v1 D hvalid hge2
    have hQ_split : eCross1 inst.inc (isQ inst) (meetPart P) =
        sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) +
        sumFin k (fun i => if J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) := by
      have htot : eCross1 inst.inc (isQ inst) (meetPart P) =
          sumFin k (fun i => eCross1 inst.inc (isEi inst i) (meetPart P)) := by
        unfold eCross1 isQ isEi
        rw [sumFin_eq_listSum, ← listSum_b2n_pub]
        have h1 : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => (inst.kind h == .qEdge i) && crossesPart inst.inc (meetPart P) h)) =
            listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n ((inst.kind h == .qEdge i) && crossesPart inst.inc (meetPart P) h))) :=
          listSum_congr_pub _ (fun i _ => (listSum_b2n_pub _ _).symm)
        rw [h1, listSum_swap_pub]
        apply listSum_congr_pub; intro h _
        rw [listSum_b2n_pub]
        cases hkd : inst.kind h with
        | h0_3 | h0_2 | i0_3 =>
          simp only [AtomEdgeKind.isQEdge, Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte]
          exact (countP_eq_zero_of_false _ (fun i => by rw [atomEdgeKind_beq_qEdge_iff]; rfl) _).symm
        | qEdge j =>
          simp only [AtomEdgeKind.isQEdge, Bool.true_and]
          cases crossesPart inst.inc (meetPart P) h
          · simp only [Bool.and_false, b2n, Bool.false_eq_true, ↓reduceIte]
            exact (countP_eq_zero_of_false _ (fun _ => rfl) _).symm
          · simp only [Bool.and_true, b2n, ↓reduceIte]
            have hcongr : (List.finRange k).countP (fun i => AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i) =
                (List.finRange k).countP (fun i => i == j) := by
              apply countP_congr; intro i _
              rw [atomEdgeKind_beq_qEdge_iff]; dsimp only
              cases hij : (i == j)
              · cases hji : (j == i)
                · rfl
                · rw [beq_iff_eq.mp hji, beq_self_eq_true] at hij; cases hij
              · rw [beq_iff_eq.mp hij, beq_self_eq_true]
            rw [hcongr, countP_finRange_beq]
      rw [htot, ← sumFin_add_pub]
      apply sumFin_congr_pub; intro i; cases J i <;> simp
    have hQJ_le_Ctot : sumFin k (fun i => if J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) ≤ Ctot inst := by
      have h1 : sumFin k (fun i => if J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) ≤
          eCross1 inst.inc (isQ inst) (meetPart P) := by rw [hQ_split]; omega
      have h2 : eCross1 inst.inc (isQ inst) (meetPart P) ≤ Ctot inst := by
        unfold eCross1 Ctot; exact countP_le_of_imp _ _ (fun h hh => ((Bool.and_eq_true _ _).mp hh).1) _
      omega
    -- Multiply `(‡)` by `k` and compare `|J| = 0` vs `|J| ≥ 1`
    have hkcr : (k * (q - 1)) * L ≤
        k * (3 * eCross1 (dropInc inst v1 D) (fun h => isH0_3 inst h && !D h) (meetPart P) +
             2 * eCross1 (dropInc inst v1 D) (fun h => isH0_2 inst h || isI0_3 inst h || D h) (meetPart P) +
             sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0)) +
        k * sumFin k (fun i => if J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) +
        k * (2 * d) := by
      have hm := Nat.mul_le_mul_left k hcr
      rw [hQ_split] at hm
      have hq_eq : numParts (meetPart P) = q := rfl
      have hd_eq : setCard D = d := rfl
      rw [hq_eq, hd_eq, ← Nat.mul_assoc] at hm
      simp only [Nat.mul_add] at hm ⊢
      omega
    cases Nat.eq_zero_or_pos (setCard J) with
    | inl hJ0 =>
      have hJall : ∀ i : Fin k, J i = false := (setCard_eq_zero_iff J).mp hJ0
      have hQJ0 : sumFin k (fun i => if J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) = 0 := by
        rw [sumFin_eq_listSum]
        refine Eq.trans (listSum_congr_pub (g := fun _ => 0) (List.finRange k) ?_) (listSum_zero_pub (List.finRange k))
        intro i _; rw [hJall i]; rfl
      rw [hQJ0, Nat.mul_zero, Nat.add_zero] at hkcr
      have hdef1 : 2 * k * d ≤ defNum := le_natMax_left _ _
      have hmul_p : sumFin k (fun i => numParts (P i) - 1) * L ≤ (k * (q - 1)) * L :=
        Nat.mul_le_mul_right L (by omega)
      have hkd : k * (2 * d) = 2 * k * d := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
      omega
    | inr hJpos =>
      have hdef2 : k * (2 * d + Ctot inst) - L ≤ defNum := le_natMax_right _ _
      have hmul_p : sumFin k (fun i => numParts (P i) - 1) * L + L ≤ (k * (q - 1)) * L := by
        have h1 : sumFin k (fun i => numParts (P i) - 1) + 1 ≤ k * (q - 1) := by omega
        have h2 := Nat.mul_le_mul_right L h1
        rw [Nat.add_mul, Nat.one_mul] at h2
        exact h2
      have hkQJ : k * sumFin k (fun i => if J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) ≤
          k * Ctot inst := Nat.mul_le_mul_left k hQJ_le_Ctot
      rw [Nat.mul_add] at hdef2
      omega

/-- **Lemma 3.7 (`childAtomSolution_of_dropBase`):**
    Rounds a fractional base `y ∈ InBasePolytope (dropMatroidUnion inst v1 D)` via
    `weighted_kls_rounding` and decomposes the integral base into `k` trimmed spanning trees,
    producing a complete `ChildAtomSolution k L n' M inst`. Shared by Claim B & Claim C! -/
theorem childAtomSolution_of_dropBase {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hk : 3 ≤ k) (hL : 4 * k ≤ L) (hn' : 3 ≤ n')
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (hrank : (dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1))
    (W_act : Fin n' → Bool) (y : Fin M → Q)
    (hy_base : InBasePolytope (dropMatroidUnion inst v1 D) y)
    (_hW_tight : ∀ v : Fin n', W_act v = true → inst.vertexDeg v = L)
    (hauto : ∀ v : Fin n', inst.vertexDeg v = L → W_act v = false →
      k - 2 ≤ b0 inst v + if v == v1 then setCard D else 0)
    (hy_deg : ∀ v : Fin n', W_act v = true →
      sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * y h) ≤
      Q.ofNat (2 * (L - k - inst.bUsed v) - cv inst v - (if 0 < cv inst v then 1 else 0))) :
    Nonempty (ChildAtomSolution k L n' M inst) := by
  have hn0 : 0 < n' := by omega
  let W : Fin M → Fin n' → Nat := childEdgeWeight inst v1 D
  let evenV : Fin n' → Bool := fun v => decide (cv inst v = 0)
  let T : Fin n' → Nat := fun v =>
    2 * (L - k - inst.bUsed v) - cv inst v - (if 0 < cv inst v then 1 else 0)
  have hW_sum : ∀ h : Fin M, sumFin n' (fun v => W h v) ≤ 6 := by
    intro h
    have hcard := inst.inc_card h
    cases hk_h : inst.kind h with
    | h0_3 | h0_2 | i0_3 =>
      have hH : isH0Plus inst h = true := by unfold isH0Plus; rw [hk_h]; rfl
      have hQ : isQ inst h = false := by unfold isQ; rw [hk_h]; rfl
      have hsum : sumFin n' (fun v => W h v) = 2 * setCard (dropInc inst v1 D h) := by
        unfold W childEdgeWeight setCard; rw [sumFin_eq_listSum]
        have h1 : listSum (List.finRange n') (fun v => if isH0Plus inst h && dropInc inst v1 D h v then 2 else if isQ inst h && inst.inc h v then 1 else 0) =
            listSum (List.finRange n') (fun v => if dropInc inst v1 D h v then 2 else 0) :=
          listSum_congr_pub _ (fun v _ => by rw [hH, hQ, Bool.true_and, Bool.false_and]; simp)
        rw [h1, listSum_ite_const_pub]
      have hle_c : setCard (dropInc inst v1 D h) ≤ setCard (inst.inc h) := by
        apply setCard_le; intro v hv
        unfold dropInc at hv
        split at hv
        · cases hv
        · exact hv
      rw [hsum]; rw [hk_h] at hcard; dsimp only at hcard; omega
    | qEdge _ =>
      have hH : isH0Plus inst h = false := by unfold isH0Plus; rw [hk_h]; rfl
      have hQ : isQ inst h = true := by unfold isQ; rw [hk_h]; rfl
      have hsum : sumFin n' (fun v => W h v) = setCard (inst.inc h) := by
        unfold W childEdgeWeight setCard; rw [sumFin_eq_listSum]
        have h1 : listSum (List.finRange n') (fun v => if isH0Plus inst h && dropInc inst v1 D h v then 2 else if isQ inst h && inst.inc h v then 1 else 0) =
            listSum (List.finRange n') (fun v => if inst.inc h v then 1 else 0) :=
          listSum_congr_pub _ (fun v _ => by rw [hH, hQ, Bool.false_and, Bool.true_and]; simp)
        rw [h1, listSum_ite_const_pub, Nat.one_mul]
      rw [hsum]; rw [hk_h] at hcard; dsimp only at hcard; omega
  have hW_even : ∀ v : Fin n', W_act v = true → evenV v = true →
      T v % 2 = 0 ∧ ∀ h : Fin M, W h v % 2 = 0 := by
    intro v _ hev
    have hcv0 : cv inst v = 0 := of_decide_eq_true hev
    refine ⟨by unfold T; rw [hcv0]; simp, fun h => ?_⟩
    unfold W childEdgeWeight
    cases (isH0Plus inst h && dropInc inst v1 D h v)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hQf : (isQ inst h && inst.inc h v) = false := by
        cases hq : (isQ inst h && inst.inc h v)
        · rfl
        · exfalso
          have hpos : 0 < cv inst v := (countP_pos_iff _ _).mpr ⟨h, mem_finRange h, hq⟩
          omega
      rw [hQf]; simp
    · simp
  have ⟨F, hF_base, hF_deg⟩ :=
    weighted_kls_rounding (dropMatroidUnion inst v1 D) W W_act evenV T y hW_sum hW_even hy_base hy_deg
  have hrank_sum : (dropMatroidUnion inst v1 D).rank setUniv = sumFin k (fun _ => n' - 1) := by
    rw [hrank, sumFin_const_pub, Nat.mul_comm]
  have ⟨Trees, hT_mem, hT_nd, hT_disj, hT_cov, hT_tree⟩ :=
    loreaUnion_base_to_trees (childInc inst v1 D) (fun _ => n') (fun _ => hn0) (fun _ => Nat.le_refl n')
      (fun _ _ v h => absurd h (Nat.not_le_of_lt v.isLt)) hrank_sum hF_base
  let assign := assignOfTrees Trees
  -- Helper: `assign h` is `some` iff `F h = true`
  have hass_isSome : ∀ h : Fin M, (assign h).isSome = F h := by
    intro h
    cases hFh : F h
    · cases ha : assign h with
      | none => rfl
      | some p =>
        rcases p with ⟨i, a, b⟩
        have hmem := (assignOfTrees_eq_some_iff hT_nd hT_disj).mp ha
        rw [(hT_mem i (h, a, b) hmem).1] at hFh; cases hFh
    · have ⟨i, hi⟩ := (hT_cov h).mp hFh
      have ⟨⟨h', a, b⟩, hmem, hh'⟩ := List.mem_map.mp hi
      dsimp only at hh'; subst hh'
      have hass : assign h' = some (i, a, b) := (assignOfTrees_eq_some_iff hT_nd hT_disj).mpr hmem
      rw [hass]; rfl
  -- Helper: `usedQ inst assign v = countP (F h && isQ inst h && inst.inc h v)`
  have husedQ_eq : ∀ v : Fin n', usedQ inst assign v =
      (List.finRange M).countP (fun h => F h && (isQ inst h && inst.inc h v)) := by
    intro v
    unfold usedQ isQ
    apply countP_congr; intro h _
    rw [hass_isSome h]
    cases F h <;> cases (inst.kind h).isQEdge <;> cases inst.inc h v <;> rfl
  have husedQ_le_cv : ∀ v : Fin n', usedQ inst assign v ≤ cv inst v := by
    intro v; rw [husedQ_eq v]; unfold cv ChildAtomInstance.totalQ isQ
    exact countP_le_of_imp _ _ (fun h hh => ((Bool.and_eq_true _ _).mp hh).2) _
  -- Helper: `trimUsedH0 inst assign v ≤ countP (F h && isH0Plus inst h && dropInc inst v1 D h v)`
  have htrim_le : ∀ v : Fin n', trimUsedH0 inst assign v ≤
      (List.finRange M).countP (fun h => F h && (isH0Plus inst h && dropInc inst v1 D h v)) := by
    intro v
    unfold trimUsedH0 isH0Plus
    apply countP_le_of_imp; intro h hh
    have ⟨hH, hm⟩ := (Bool.and_eq_true _ _).mp hh
    cases hass : assign h with
    | none => rw [hass] at hm; cases hm
    | some p =>
      rcases p with ⟨i, a, b⟩
      rw [hass] at hm
      have hmem := (assignOfTrees_eq_some_iff hT_nd hT_disj).mp hass
      have hp := hT_mem i (h, a, b) hmem
      have hda : dropInc inst v1 D h a = true := ((Bool.and_eq_true _ _).mp hp.2.1).2
      have hdb : dropInc inst v1 D h b = true := ((Bool.and_eq_true _ _).mp hp.2.2.1).2
      rw [hp.1, hH, Bool.true_and, Bool.true_and]
      cases (Bool.or_eq_true _ _).mp hm with
      | inl hav => rw [← beq_iff_eq.mp hav]; exact hda
      | inr hbv => rw [← beq_iff_eq.mp hbv]; exact hdb
  refine ⟨{
    assign := assign
    valid := fun h i a b hass => by
      have hmem := (assignOfTrees_eq_some_iff hT_nd hT_disj).mp hass
      have hp := hT_mem i (h, a, b) hmem
      have hca := (Bool.and_eq_true _ _).mp hp.2.1
      have hcb := (Bool.and_eq_true _ _).mp hp.2.2.1
      have hinc_a : inst.inc h a = true := by
        have := hca.2; unfold dropInc at this; split at this
        · cases this
        · exact this
      have hinc_b : inst.inc h b = true := by
        have := hcb.2; unfold dropInc at this; split at this
        · cases this
        · exact this
      refine ⟨hp.2.2.2.1, hinc_a, hinc_b, fun j hkj => ?_⟩
      have hallow := hca.1
      unfold isH0Plus isEi at hallow; rw [hkj] at hallow
      simp only [AtomEdgeKind.isH0Plus, Bool.false_or] at hallow
      have heq := beq_iff_eq.mp hallow
      injection heq with hji; exact hji.symm
    connected := fun i => by
      refine ⟨hn0, fun x y => ?_⟩
      have hreach : TrimReach (Trees i) x y := (hT_tree i).2.1 x y x.isLt y.isLt
      apply trimReach_to_adjReach _ hreach
      intro e he
      have hass : assign e.1 = some (i, e.2.1, e.2.2) :=
        (assignOfTrees_eq_some_iff hT_nd hT_disj).mpr he
      exact ⟨⟨e.1, Or.inl hass⟩, ⟨e.1, Or.inr hass⟩⟩
    tight_bound := fun v hdeg => by
      have huq_le := husedQ_le_cv v
      cases hWv : W_act v
      · -- `W_act v = false`: automatic unused-edge guarantee from `hauto`
        have haut := hauto v hdeg hWv
        have hdecomp := vertexDeg_decomp inst v
        have hdrop_cnt : (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v) +
            (if v == v1 then setCard D else 0) = hv inst v := by
          cases hvv1 : (v == v1)
          · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            have hne : v ≠ v1 := fun heq => by rw [heq, beq_self_eq_true] at hvv1; cases hvv1
            unfold hv
            exact countP_congr _ (fun h _ => by rw [dropInc_eq_of_ne_v1 inst v1 D h hne])
          · have heq : v = v1 := beq_iff_eq.mp hvv1
            subst v
            simp only [↓reduceIte]
            unfold setCard hv
            rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
            apply sumFin_congr_pub; intro h
            cases hDh : D h
            · rw [dropInc_eq_of_not_D inst v1 D hDh]; simp [b2n]
            · have ⟨h3, hv1⟩ := hvalid h hDh
              have hH : isH0Plus inst h = true := by
                unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
                cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | cases h3 | rfl
              have hdf : dropInc inst v1 D h v1 = false := by
                unfold dropInc; rw [hDh, beq_self_eq_true]; rfl
              rw [hH, hv1, hdf]; rfl
        have htrim_hv : trimUsedH0 inst assign v ≤
            (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v) :=
          Nat.le_trans (htrim_le v)
            (countP_le_of_imp _ _ (fun h hh => ((Bool.and_eq_true _ _).mp hh).2) _)
        unfold bTot at hdecomp
        unfold b0 at haut
        unfold cv at huq_le hdecomp
        omega
      · -- `W_act v = true`: rounded LP bound from `hF_deg`
        have hbd := hF_deg v hWv
        have hTC := tight_vertex_TC inst hn' hdeg
        unfold bTot at hTC
        have hsum_F : sumSet F (fun h => W h v) =
            2 * (List.finRange M).countP (fun h => F h && (isH0Plus inst h && dropInc inst v1 D h v)) +
            usedQ inst assign v := by
          rw [husedQ_eq v]
          unfold sumSet W childEdgeWeight
          rw [sumFin_eq_listSum, ← listSum_ite_const_pub _ _ 2, ← listSum_b2n_pub, ← listSum_add_pub]
          apply listSum_congr_pub; intro h _
          dsimp only
          cases hFh : F h
          · simp [b2n]
          · cases hH : isH0Plus inst h
            · have hQ : isQ inst h = true := by
                unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
                cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
              rw [hQ]; cases inst.inc h v <;> simp [b2n]
            · have hQ : isQ inst h = false := by
                unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
                cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
              rw [hQ]; cases dropInc inst v1 D h v <;> simp [b2n]
        have hbd2 : sumSet F (fun e => W e v) ≤ 2 * (L - (k - 2) - inst.bUsed v) - inst.totalQ v := by
          have hT_bonus : T v + (if evenV v then 4 else 5) = 2 * (L - (k - 2) - inst.bUsed v) - cv inst v := by
            unfold T evenV
            cases Nat.eq_zero_or_pos (cv inst v) with
            | inl h0 => simp only [h0, Nat.lt_irrefl, ↓reduceIte, decide_true]; omega
            | inr hp =>
              have hne : cv inst v ≠ 0 := by omega
              simp only [hp, ↓reduceIte, decide_eq_false hne, Bool.false_eq_true]; omega
          change sumSet F (fun e => W e v) ≤ T v + (if evenV v then 4 else 5) at hbd
          rw [hT_bonus] at hbd
          exact hbd
        have htr := htrim_le v
        unfold cv at huq_le hTC
        omega
  }⟩

/-! ## 4. Section 4 Proof of Claim B (All `k ≥ 3`, All Odd `L ≥ 5 * k`) -/

theorem exists_subset_of_card {M : Nat} (S : Fin M → Bool) :
    ∀ d : Nat, d ≤ setCard S → ∃ D : Fin M → Bool, setSub D S ∧ setCard D = d
  | 0, _ => ⟨setEmpty, (fun _ h => by cases h), setCard_empty M⟩
  | d + 1, hd => by
    have hpos : 0 < setCard S := by omega
    have ⟨h0, hSh0⟩ := (setCard_pos_iff S).mp hpos
    let S' : Fin M → Bool := fun h => (h != h0) && S h
    have hS'_card : setCard S' + 1 = setCard S := by
      have hrem := countP_remove_one S (noDup_finRange M) (mem_finRange h0)
      rw [hSh0] at hrem; unfold b2n at hrem; simp at hrem; exact hrem
    have ⟨D', hD'sub, hD'card⟩ := exists_subset_of_card S' d (by omega)
    let D : Fin M → Bool := fun h => (h == h0) || D' h
    have hD'h0 : D' h0 = false := by
      cases h : D' h0
      · rfl
      · have hs := hD'sub h0 h; unfold S' at hs; simp at hs
    refine ⟨D, ?_, ?_⟩
    · intro h hDh
      cases (Bool.or_eq_true _ _).mp hDh with
      | inl heq => rw [beq_iff_eq.mp heq]; exact hSh0
      | inr hD'h => exact ((Bool.and_eq_true _ _).mp (hD'sub h hD'h)).2
    · have hrem := countP_remove_one D (noDup_finRange M) (mem_finRange h0)
      have hDh0 : D h0 = true := by unfold D; rw [beq_self_eq_true]; rfl
      have hcongr : (List.finRange M).countP (fun h => (h != h0) && D h) = setCard D' := by
        unfold setCard; apply countP_congr; intro h _
        unfold D
        cases hh0 : (h == h0)
        · simp [bne, hh0]
        · rw [beq_iff_eq.mp hh0, hD'h0]; simp [bne]
      rw [hcongr, hDh0] at hrem
      unfold b2n at hrem; simp at hrem
      unfold setCard
      omega

/-- Bridge from `(y1, y)` deficit bound to pure `Nat` LP feasibility at vertex `v` (shared with Claim C!). -/
theorem lp_deg_of_nat_margin {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (hLpos : 0 < L) (v1 : Fin n') (D : Fin M → Bool)
    (y1 y : Fin M → Q) (defNum : Nat)
    (hy1_le_z : ∀ h : Fin M, y1 h ≤ stdWeight inst D h)
    (hy1_le_y : ∀ h : Fin M, y1 h ≤ y h)
    (hdef : sumFinQ M (fun h => y h - y1 h) ≤ Q.ofNat defNum / Q.ofNat L)
    (v : Fin n') (T_LP : Nat)
    (hnat :
      sumFin M (fun h => childEdgeWeight inst v1 D h v * stdWeightNum inst D h) +
      2 * defNum ≤ L * T_LP) :
    sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * y h) ≤ Q.ofNat T_LP := by
  have hLposQ : (0 : Q) < Q.ofNat L := Q.ofNat_pos hLpos
  have hsplit : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * y h) =
      sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * y1 h) +
      sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * (y h - y1 h)) := by
    rw [← sumFinQ_add_pub]
    apply sumFinQ_congr_pub; intro h
    rw [← Q.left_distrib, Q.add_comm (y1 h), Q.sub_eq_add_neg, Q.add_assoc,
        Q.neg_add_cancel, Q.add_zero]
  have h1 : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * y1 h) ≤
      Q.ofNat (sumFin M (fun h => childEdgeWeight inst v1 D h v * stdWeightNum inst D h)) / Q.ofNat L := by
    have hle : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * y1 h) ≤
        sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * stdWeight inst D h) :=
      sumFinQ_le_pub (fun h =>
        Q.mul_le_mul_of_nonneg_left (hy1_le_z h) (Q.ofNat_nonneg _))
    have heq : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * stdWeight inst D h) =
        Q.ofNat (sumFin M (fun h => childEdgeWeight inst v1 D h v * stdWeightNum inst D h)) / Q.ofNat L := by
      have hcongr : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * stdWeight inst D h) =
          sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v * stdWeightNum inst D h) * Q.inv (Q.ofNat L)) := by
        apply sumFinQ_congr_pub; intro h
        rw [stdWeight_eq_div, Q.div_eq_mul_inv, ← Q.mul_assoc, ← Q.ofNat_mul]
      rw [hcongr, sumFinQ_mul_right_pub, sumFinQ_ofNat_pub, Q.div_eq_mul_inv]
    rw [heq] at hle; exact hle
  have h2 : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * (y h - y1 h)) ≤
      Q.ofNat (2 * defNum) / Q.ofNat L := by
    have hWle2 : ∀ h : Fin M, childEdgeWeight inst v1 D h v ≤ 2 := fun h => by
      unfold childEdgeWeight
      split
      · exact Nat.le_refl 2
      · split <;> omega
    have hle1 : sumFinQ M (fun h => Q.ofNat (childEdgeWeight inst v1 D h v) * (y h - y1 h)) ≤
        sumFinQ M (fun h => Q.ofNat 2 * (y h - y1 h)) :=
      sumFinQ_le_pub (fun h =>
        Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat.mpr (hWle2 h))
          (Q.sub_nonneg.mpr (hy1_le_y h)))
    rw [sumFinQ_mul_left_pub] at hle1
    have hle2 := Q.mul_le_mul_of_nonneg_left hdef (Q.ofNat_nonneg 2)
    rw [Q.div_eq_mul_inv, ← Q.mul_assoc, ← Q.ofNat_mul, ← Q.div_eq_mul_inv] at hle2
    exact Q.le_trans hle1 hle2
  rw [hsplit]
  have hsum := Q.add_le_add h1 h2
  rw [Q.div_eq_mul_inv, Q.div_eq_mul_inv, ← Q.right_distrib, ← Q.ofNat_add, ← Q.div_eq_mul_inv] at hsum
  apply Q.le_trans hsum
  rw [Q.div_le_iff hLposQ, Q.mul_comm, ← Q.ofNat_mul]
  exact Q.ofNat_le_ofNat.mpr hnat

/-- Scaled integer weight bound on `L * L_v(z̃)` in canonical right-associated form (shared with Claim C!). -/
theorem drop_z_weight_ub_general {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    {v : Fin n'} (hdeg : inst.vertexDeg v = L) :
    sumFin M (fun h => childEdgeWeight inst v1 D h v * stdWeightNum inst D h) +
      6 * (k * inst.bUsed v) + 6 * (k * b0 inst v) + 5 * (k * cv inst v) +
      6 * (k * (if v == v1 then setCard D else 0)) ≤ 6 * (k * L) := by
  let dv := if v == v1 then setCard D else 0
  have hdrop_cnt : (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v) + dv =
      hv inst v := by
    unfold dv
    cases hvv1 : (v == v1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hne : v ≠ v1 := fun heq => by rw [heq, beq_self_eq_true] at hvv1; cases hvv1
      unfold hv; exact countP_congr _ (fun h _ => by rw [dropInc_eq_of_ne_v1 inst v1 D h hne])
    · have heq : v = v1 := beq_iff_eq.mp hvv1; subst v
      simp only [↓reduceIte]; unfold setCard hv
      rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
      apply sumFin_congr_pub; intro h
      cases hDh : D h
      · rw [dropInc_eq_of_not_D inst v1 D hDh]; simp [b2n]
      · have ⟨h3, hv1⟩ := hvalid h hDh
        have hH : isH0Plus inst h = true := by
          unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
          cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | cases h3 | rfl
        have hdf : dropInc inst v1 D h v1 = false := by unfold dropInc; rw [hDh, beq_self_eq_true]; rfl
        rw [hH, hv1, hdf]; rfl
  have hsum_le : sumFin M (fun h => childEdgeWeight inst v1 D h v * stdWeightNum inst D h) ≤
      6 * (k * (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v)) +
      k * cv inst v := by
    rw [← Nat.mul_assoc]
    unfold cv ChildAtomInstance.totalQ
    rw [← listSum_ite_const_pub _ _ (6 * k), ← listSum_ite_const_pub _ _ k,
        ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_add_pub]
    apply sumFin_le_pub; intro h
    unfold childEdgeWeight stdWeightNum
    cases hH : isH0Plus inst h
    · have hQ : isQ inst h = true := by
        unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
      have h3 : isH0_3 inst h = false := by
        unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
      rw [hQ, h3]; unfold isQ at hQ; rw [hQ]; cases inst.inc h v <;> simp
    · have hQ : isQ inst h = false := by
        unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
      rw [hQ]
      cases dropInc inst v1 D h v
      · simp
      · cases (isH0_3 inst h && !D h) <;> simp <;> omega
  have hdecomp := vertexDeg_decomp inst v
  unfold bTot at hdecomp
  unfold b0
  have hmul : 6 * (k * hv inst v) + 6 * (k * inst.bUsed v) + 6 * (k * inst.b2FreeAt v) + 6 * (k * cv inst v) =
      6 * (k * L) := by
    have hsumL : hv inst v + inst.bUsed v + inst.b2FreeAt v + cv inst v = L := by omega
    have h := congrArg (fun t => 6 * (k * t)) hsumL
    simp only [Nat.mul_add] at h
    exact h
  have hmul2 : 6 * (k * (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v)) +
      6 * (k * dv) = 6 * (k * hv inst v) := by
    rw [← Nat.mul_add, ← Nat.mul_add, hdrop_cnt]
  change _ + 6 * (k * dv) ≤ 6 * (k * L)
  omega

/-- Scaled integer weight bound on `L * L_{v1}(z̃)` when ALL `3`-edges at `v1` are dropped (`setCard D = av inst v1`). -/
theorem drop_z_weight_ub_no3 {k L n' M : Nat} (inst : ChildAtomInstance k L n' M)
    (v1 : Fin n') (D : Fin M → Bool) (hvalid : IsValidDrop inst v1 D)
    (hdeg : inst.vertexDeg v1 = L) (hall : setCard D = av inst v1) :
    sumFin M (fun h => childEdgeWeight inst v1 D h v1 * stdWeightNum inst D h) +
      4 * (k * inst.bUsed v1) + 4 * (k * b0 inst v1) + 3 * (k * cv inst v1) +
      4 * (k * setCard D) ≤ 4 * (k * L) := by
  have hno3 : ∀ h : Fin M, isH0_3 inst h = true → inst.inc h v1 = true → D h = true := by
    intro h h3 hv1
    cases hDh : D h
    · exfalso
      have hremD := countP_remove_one D (noDup_finRange M) (mem_finRange h)
      have hremA := countP_remove_one (fun x => isH0_3 inst x && inst.inc x v1) (noDup_finRange M) (mem_finRange h)
      have hle_rem : (List.finRange M).countP (fun x => (x != h) && D x) ≤
          (List.finRange M).countP (fun x => (x != h) && (isH0_3 inst x && inst.inc x v1)) := by
        apply countP_le_of_imp; intro x hx
        have ⟨hne, hDx⟩ := (Bool.and_eq_true _ _).mp hx
        have ⟨hx3, hxv1⟩ := hvalid x hDx
        rw [hne, hx3, hxv1]; rfl
      rw [hDh] at hremD; rw [h3, hv1] at hremA
      unfold setCard av at hall; unfold b2n at hremD hremA; simp at hremD hremA
      omega
    · rfl
  have hdrop_cnt : (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v1) + setCard D =
      hv inst v1 := by
    unfold setCard hv
    rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_add_pub]
    apply sumFin_congr_pub; intro h
    cases hDh : D h
    · rw [dropInc_eq_of_not_D inst v1 D hDh]; simp [b2n]
    · have ⟨h3, hv1⟩ := hvalid h hDh
      have hH : isH0Plus inst h = true := by
        unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
        cases hk' : inst.kind h <;> rw [hk'] at h3 <;> dsimp only at h3 ⊢ <;> first | cases h3 | rfl
      have hdf : dropInc inst v1 D h v1 = false := by unfold dropInc; rw [hDh, beq_self_eq_true]; rfl
      rw [hH, hv1, hdf]; rfl
  have hsum_le : sumFin M (fun h => childEdgeWeight inst v1 D h v1 * stdWeightNum inst D h) ≤
      4 * (k * (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v1)) +
      k * cv inst v1 := by
    rw [← Nat.mul_assoc]
    unfold cv ChildAtomInstance.totalQ
    rw [← listSum_ite_const_pub _ _ (4 * k), ← listSum_ite_const_pub _ _ k,
        ← sumFin_eq_listSum, ← sumFin_eq_listSum, ← sumFin_add_pub]
    apply sumFin_le_pub; intro h
    unfold childEdgeWeight stdWeightNum
    cases hH : isH0Plus inst h
    · have hQ : isQ inst h = true := by
        unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
      have h3 : isH0_3 inst h = false := by
        unfold isH0Plus isH0_3 AtomEdgeKind.isH0Plus at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
      rw [hQ, h3]; unfold isQ at hQ; rw [hQ]; cases inst.inc h v1 <;> simp
    · have hQ : isQ inst h = false := by
        unfold isH0Plus isQ AtomEdgeKind.isH0Plus AtomEdgeKind.isQEdge at *
        cases hk' : inst.kind h <;> rw [hk'] at hH <;> dsimp only at hH ⊢ <;> first | cases hH | rfl
      rw [hQ]
      cases hdr : dropInc inst v1 D h v1
      · simp
      · have hincv1 : inst.inc h v1 = true := by
          unfold dropInc at hdr; split at hdr
          · cases hdr
          · exact hdr
        have hnot3 : (isH0_3 inst h && !D h) = false := by
          cases h3 : isH0_3 inst h
          · rfl
          · rw [hno3 h h3 hincv1]; rfl
        rw [hnot3]; simp; omega
  have hdecomp := vertexDeg_decomp inst v1
  unfold bTot at hdecomp
  unfold b0
  have hmul : 4 * (k * hv inst v1) + 4 * (k * inst.bUsed v1) + 4 * (k * inst.b2FreeAt v1) + 4 * (k * cv inst v1) =
      4 * (k * L) := by
    have hsumL : hv inst v1 + inst.bUsed v1 + inst.b2FreeAt v1 + cv inst v1 = L := by omega
    have h := congrArg (fun t => 4 * (k * t)) hsumL
    simp only [Nat.mul_add] at h
    exact h
  have hmul2 : 4 * (k * (List.finRange M).countP (fun h => isH0Plus inst h && dropInc inst v1 D h v1)) +
      4 * (k * setCard D) = 4 * (k * hv inst v1) := by
    rw [← Nat.mul_add, ← Nat.mul_add, hdrop_cnt]
  omega

/-- Exact identity for `L * T_LP` in canonical right-associated form (shared with Claim C!). -/
theorem mul_TLP_identity (k L b c eta2 : Nat)
    (hk : 3 ≤ k) (hL4 : 4 * k ≤ L) (hTC : 2 * b + c ≤ L - 1) (heta : eta2 ≤ 1) :
    L * (2 * (L - k - b) - c - eta2) + L * (2 * b + c) + L * eta2 + 2 * (k * L) = 2 * (L * L) := by
  have h1 : (2 * (L - k - b) - c - eta2) + (2 * b + c) + eta2 + 2 * k = 2 * L := by omega
  calc L * (2 * (L - k - b) - c - eta2) + L * (2 * b + c) + L * eta2 + 2 * (k * L)
      = L * (2 * (L - k - b) - c - eta2) + L * (2 * b + c) + L * eta2 + L * (2 * k) := by
          congr 1; rw [Nat.mul_comm L (2 * k), Nat.mul_assoc]
    _ = L * ((2 * (L - k - b) - c - eta2) + (2 * b + c) + eta2 + 2 * k) := by
          simp only [Nat.mul_add]
    _ = L * (2 * L) := by rw [h1]
    _ = 2 * (L * L) := by rw [Nat.mul_comm L (2 * L), Nat.mul_assoc]

/-- Pure-`Nat` arithmetic core for Subcase I.0a (`defNum = 0`). -/
private theorem section4_I0a_core (k L b c eta2 : Nat)
    (hk : 3 ≤ k) (hodd : L % 2 = 1) (hL5 : 5 * k ≤ L)
    (hTC : 2 * b + c ≤ L - 1) (heta : eta2 ≤ 1) (heta0 : c = 0 → eta2 = 0) :
    8 * (k * L) + L * (2 * b + c) + L * eta2 ≤ 2 * (L * L) + 6 * (k * b) + 5 * (k * c) := by
  have h5kL : 5 * (k * L) ≤ L * L := by
    have := Nat.mul_le_mul_right L hL5; rwa [Nat.mul_assoc] at this
  have hLeta : L * eta2 ≤ L := by
    have := Nat.mul_le_mul_left L heta; rwa [Nat.mul_one] at this
  have hLsub3 : (L - 3 * k) + 3 * k = L := by omega
  cases Nat.eq_zero_or_pos c with
  | inl hc0 =>
    have he0 := heta0 hc0
    subst hc0; subst he0
    have hL3 : (L - 3 * k) * (2 * b) ≤ (L - 3 * k) * (L - 1) :=
      Nat.mul_le_mul_left (L - 3 * k) (by omega)
    have hE1 : (L - 3 * k) * (2 * b) + 6 * (k * b) = L * (2 * b) := by
      have h1 : 3 * k * (2 * b) = 6 * (k * b) := by
        rw [Nat.mul_assoc 3 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
            Nat.mul_assoc 2 k b, ← Nat.mul_assoc 3 2 (k * b)]
      rw [← h1, ← Nat.add_mul, hLsub3]
    have hE2 : (L - 3 * k) * (L - 1) + 3 * (k * (L - 1)) = L * (L - 1) := by
      rw [← Nat.mul_assoc 3 k (L - 1), ← Nat.add_mul, hLsub3]
    have hL1 : L * (L - 1) + L = L * L := by
      calc L * (L - 1) + L = L * (L - 1) + L * 1 := by rw [Nat.mul_one]
        _ = L * ((L - 1) + 1) := (Nat.mul_add _ _ _).symm
        _ = L * L := by congr 1; omega
    have h3k1 : 3 * (k * (L - 1)) + 3 * k = 3 * (k * L) := by
      calc 3 * (k * (L - 1)) + 3 * k = 3 * (k * (L - 1) + k * 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = 3 * (k * ((L - 1) + 1)) := by rw [← Nat.mul_add]
        _ = 3 * (k * L) := by congr 2; omega
    simp only [Nat.add_zero, Nat.mul_zero]
    omega
  | inr hcpos =>
    cases Nat.eq_or_lt_of_le hcpos with
    | inl hc1 =>
      have hc1' : c = 1 := hc1.symm
      subst hc1'
      have h2b_le : 2 * b ≤ L - 3 := by omega
      have hL3 : (L - 3 * k) * (2 * b) ≤ (L - 3 * k) * (L - 3) :=
        Nat.mul_le_mul_left (L - 3 * k) h2b_le
      have hE1 : (L - 3 * k) * (2 * b) + 6 * (k * b) = L * (2 * b) := by
        have h1 : 3 * k * (2 * b) = 6 * (k * b) := by
          rw [Nat.mul_assoc 3 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
              Nat.mul_assoc 2 k b, ← Nat.mul_assoc 3 2 (k * b)]
        rw [← h1, ← Nat.add_mul, hLsub3]
      have hE2 : (L - 3 * k) * (L - 3) + 3 * (k * (L - 3)) = L * (L - 3) := by
        rw [← Nat.mul_assoc 3 k (L - 3), ← Nat.add_mul, hLsub3]
      have hL3' : L * (L - 3) + 3 * L = L * L := by
        calc L * (L - 3) + 3 * L = L * (L - 3) + L * 3 := by rw [Nat.mul_comm 3 L]
          _ = L * ((L - 3) + 3) := (Nat.mul_add _ _ _).symm
          _ = L * L := by congr 1; omega
      have h3k3 : 3 * (k * (L - 3)) + 9 * k = 3 * (k * L) := by
        calc 3 * (k * (L - 3)) + 9 * k = 3 * (k * (L - 3) + k * 3) := by
              rw [Nat.mul_add, Nat.mul_comm k 3, ← Nat.mul_assoc]; omega
          _ = 3 * (k * ((L - 3) + 3)) := by rw [← Nat.mul_add]
          _ = 3 * (k * L) := by congr 2; omega
      have hL2b1 : L * (2 * b + 1) = L * (2 * b) + L := by rw [Nat.mul_add, Nat.mul_one]
      rw [hL2b1, Nat.mul_one]
      omega
    | inr hc2 =>
      have hL3 : (L - 3 * k) * (2 * b + c) ≤ (L - 3 * k) * (L - 1) :=
        Nat.mul_le_mul_left (L - 3 * k) hTC
      have hE1 : (L - 3 * k) * (2 * b + c) + 6 * (k * b) + 3 * (k * c) = L * (2 * b + c) := by
        have h1 : 3 * k * (2 * b + c) = 6 * (k * b) + 3 * (k * c) := by
          rw [Nat.mul_add, Nat.mul_assoc 3 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
              Nat.mul_assoc 2 k b, ← Nat.mul_assoc 3 2 (k * b), Nat.mul_assoc 3 k c]
        rw [Nat.add_assoc, ← h1, ← Nat.add_mul, hLsub3]
      have hE2 : (L - 3 * k) * (L - 1) + 3 * (k * (L - 1)) = L * (L - 1) := by
        rw [← Nat.mul_assoc 3 k (L - 1), ← Nat.add_mul, hLsub3]
      have hL1 : L * (L - 1) + L = L * L := by
        calc L * (L - 1) + L = L * (L - 1) + L * 1 := by rw [Nat.mul_one]
          _ = L * ((L - 1) + 1) := (Nat.mul_add _ _ _).symm
          _ = L * L := by congr 1; omega
      have h3k1 : 3 * (k * (L - 1)) + 3 * k = 3 * (k * L) := by
        calc 3 * (k * (L - 1)) + 3 * k = 3 * (k * (L - 1) + k * 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 3 * (k * ((L - 1) + 1)) := by rw [← Nat.mul_add]
          _ = 3 * (k * L) := by congr 2; omega
      have hkc2 : 2 * k ≤ k * c := by
        have := Nat.mul_le_mul_left k (by omega : 2 ≤ c); rwa [Nat.mul_comm k 2] at this
      omega

/-- Shared Section 4 arithmetic core (`(◇)` in pure `Nat`): handles Subcases I.0b and I.1(iv). -/
private theorem section4_diamond_core (k L b c eta2 X : Nat)
    (hk : 3 ≤ k) (hL5 : 5 * k ≤ L) (hTC : 2 * b + c ≤ L - 1) (heta : eta2 ≤ 1) (hX : 2 * b + X ≤ L + 2) :
    8 * (k * L) + L * (2 * b + c) + L * eta2 + 2 * (k * X) ≤
    2 * (L * L) + 2 * L + 6 * (k * b) + 5 * (k * c) := by
  have h5kL : 5 * (k * L) ≤ L * L := by
    have := Nat.mul_le_mul_right L hL5; rwa [Nat.mul_assoc] at this
  have hLeta : L * eta2 ≤ L := by
    have := Nat.mul_le_mul_left L heta; rwa [Nat.mul_one] at this
  have hLsub : (L - 5 * k) + 5 * k = L := by omega
  have hdiam : (L - 5 * k) * (2 * b + c) ≤ (L - 5 * k) * (L - 1) :=
    Nat.mul_le_mul_left (L - 5 * k) hTC
  have hE1 : (L - 5 * k) * (2 * b + c) + 10 * (k * b) + 5 * (k * c) = L * (2 * b + c) := by
    have h1 : 5 * k * (2 * b + c) = 10 * (k * b) + 5 * (k * c) := by
      rw [Nat.mul_add, Nat.mul_assoc 5 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b, ← Nat.mul_assoc 5 2 (k * b), Nat.mul_assoc 5 k c]
    rw [Nat.add_assoc, ← h1, ← Nat.add_mul, hLsub]
  have hE2 : (L - 5 * k) * (L - 1) + 5 * (k * (L - 1)) = L * (L - 1) := by
    rw [← Nat.mul_assoc 5 k (L - 1), ← Nat.add_mul, hLsub]
  have hL1 : L * (L - 1) + L = L * L := by
    calc L * (L - 1) + L = L * (L - 1) + L * 1 := by rw [Nat.mul_one]
      _ = L * ((L - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = L * L := by congr 1; omega
  have h5k1 : 5 * (k * (L - 1)) + 5 * k = 5 * (k * L) := by
    calc 5 * (k * (L - 1)) + 5 * k = 5 * (k * (L - 1) + k * 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 5 * (k * ((L - 1) + 1)) := by rw [← Nat.mul_add]
      _ = 5 * (k * L) := by congr 2; omega
  have h2kX : 4 * (k * b) + 2 * (k * X) ≤ 2 * (k * L) + 4 * k := by
    have hle := Nat.mul_le_mul_left (2 * k) hX
    have hl : 2 * k * (2 * b + X) = 4 * (k * b) + 2 * (k * X) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b, ← Nat.mul_assoc 2 2 (k * b), Nat.mul_assoc 2 k X]
    have hr : 2 * k * (L + 2) = 2 * (k * L) + 4 * k := by
      rw [Nat.mul_add, Nat.mul_assoc 2 k L]; omega
    rw [hl, hr] at hle; exact hle
  omega

/-- Pure-`Nat` arithmetic core for Subcase I.1(ii) (`d = av v1`, no remaining 3-edges at `v1`). -/
private theorem section4_I1_ii_core (k L b c eta2 d C : Nat)
    (hk : 3 ≤ k) (hL5 : 5 * k ≤ L) (hTC : 2 * b + c ≤ L - 1) (heta : eta2 ≤ 1)
    (hbC : b + C ≤ L - (k - 2)) :
    6 * (k * L) + L * (2 * b + c) + L * eta2 + 4 * (k * d) + 2 * (k * C) ≤
    2 * (L * L) + 2 * L + 4 * (k * b) + 3 * (k * c) + 4 * (k * d) := by
  have h5kL : 5 * (k * L) ≤ L * L := by
    have := Nat.mul_le_mul_right L hL5; rwa [Nat.mul_assoc] at this
  have hLeta : L * eta2 ≤ L := by
    have := Nat.mul_le_mul_left L heta; rwa [Nat.mul_one] at this
  have hLsub3 : (L - 3 * k) + 3 * k = L := by omega
  have hL3 : (L - 3 * k) * (2 * b + c) ≤ (L - 3 * k) * (L - 1) :=
    Nat.mul_le_mul_left (L - 3 * k) hTC
  have hE1 : (L - 3 * k) * (2 * b + c) + 6 * (k * b) + 3 * (k * c) = L * (2 * b + c) := by
    have h1 : 3 * k * (2 * b + c) = 6 * (k * b) + 3 * (k * c) := by
      rw [Nat.mul_add, Nat.mul_assoc 3 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b, ← Nat.mul_assoc 3 2 (k * b), Nat.mul_assoc 3 k c]
    rw [Nat.add_assoc, ← h1, ← Nat.add_mul, hLsub3]
  have hE2 : (L - 3 * k) * (L - 1) + 3 * (k * (L - 1)) = L * (L - 1) := by
    rw [← Nat.mul_assoc 3 k (L - 1), ← Nat.add_mul, hLsub3]
  have hL1 : L * (L - 1) + L = L * L := by
    calc L * (L - 1) + L = L * (L - 1) + L * 1 := by rw [Nat.mul_one]
      _ = L * ((L - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = L * L := by congr 1; omega
  have h3k1 : 3 * (k * (L - 1)) + 3 * k = 3 * (k * L) := by
    calc 3 * (k * (L - 1)) + 3 * k = 3 * (k * (L - 1) + k * 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 3 * (k * ((L - 1) + 1)) := by rw [← Nat.mul_add]
      _ = 3 * (k * L) := by congr 2; omega
  have h2kC : 2 * (k * b) + 2 * (k * C) ≤ 2 * (k * L) + 4 * k := by
    have hle := Nat.mul_le_mul_left (2 * k) (by omega : b + C ≤ L + 2)
    have hl : 2 * k * (b + C) = 2 * (k * b) + 2 * (k * C) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 k b, Nat.mul_assoc 2 k C]
    have hr : 2 * k * (L + 2) = 2 * (k * L) + 4 * k := by
      rw [Nat.mul_add, Nat.mul_assoc 2 k L]; omega
    rw [hl, hr] at hle; exact hle
  omega

/-- Pure-`Nat` arithmetic core for Subcase I.1(iii) (`d = bUsed v1 - k`). -/
private theorem section4_I1_iii_core (k L b c eta2 d C : Nat)
    (hk : 3 ≤ k) (hL5 : 5 * k ≤ L) (hTC : 2 * b + c ≤ L - 1) (heta : eta2 ≤ 1)
    (hCd : C + 2 * b ≤ L + 2 + d) :
    8 * (k * L) + L * (2 * b + c) + L * eta2 + 4 * (k * d) + 2 * (k * C) ≤
    2 * (L * L) + 2 * L + 6 * (k * b) + 5 * (k * c) + 6 * (k * d) := by
  have h5kL : 5 * (k * L) ≤ L * L := by
    have := Nat.mul_le_mul_right L hL5; rwa [Nat.mul_assoc] at this
  have hLeta : L * eta2 ≤ L := by
    have := Nat.mul_le_mul_left L heta; rwa [Nat.mul_one] at this
  have hLsub : (L - 5 * k) + 5 * k = L := by omega
  have hdiam : (L - 5 * k) * (2 * b + c) ≤ (L - 5 * k) * (L - 1) :=
    Nat.mul_le_mul_left (L - 5 * k) hTC
  have hE1 : (L - 5 * k) * (2 * b + c) + 10 * (k * b) + 5 * (k * c) = L * (2 * b + c) := by
    have h1 : 5 * k * (2 * b + c) = 10 * (k * b) + 5 * (k * c) := by
      rw [Nat.mul_add, Nat.mul_assoc 5 k (2 * b), ← Nat.mul_assoc k 2 b, Nat.mul_comm k 2,
          Nat.mul_assoc 2 k b, ← Nat.mul_assoc 5 2 (k * b), Nat.mul_assoc 5 k c]
    rw [Nat.add_assoc, ← h1, ← Nat.add_mul, hLsub]
  have hE2 : (L - 5 * k) * (L - 1) + 5 * (k * (L - 1)) = L * (L - 1) := by
    rw [← Nat.mul_assoc 5 k (L - 1), ← Nat.add_mul, hLsub]
  have hL1 : L * (L - 1) + L = L * L := by
    calc L * (L - 1) + L = L * (L - 1) + L * 1 := by rw [Nat.mul_one]
      _ = L * ((L - 1) + 1) := (Nat.mul_add _ _ _).symm
      _ = L * L := by congr 1; omega
  have h5k1 : 5 * (k * (L - 1)) + 5 * k = 5 * (k * L) := by
    calc 5 * (k * (L - 1)) + 5 * k = 5 * (k * (L - 1) + k * 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = 5 * (k * ((L - 1) + 1)) := by rw [← Nat.mul_add]
      _ = 5 * (k * L) := by congr 2; omega
  have h2kCd : 2 * (k * C) + 4 * (k * b) ≤ 2 * (k * L) + 4 * k + 2 * (k * d) := by
    have hle := Nat.mul_le_mul_left (2 * k) hCd
    have hl : 2 * k * (C + 2 * b) = 2 * (k * C) + 4 * (k * b) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 k C, Nat.mul_assoc 2 k (2 * b), ← Nat.mul_assoc k 2 b,
          Nat.mul_comm k 2, Nat.mul_assoc 2 k b, ← Nat.mul_assoc 2 2 (k * b)]
    have hr : 2 * k * (L + 2 + d) = 2 * (k * L) + 4 * k + 2 * (k * d) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc 2 k L, Nat.mul_assoc 2 k d]; omega
    rw [hl, hr] at hle; exact hle
  omega

/-- **Section 4 (`child_atom_solver_B`):** solves every `n' ≥ 3` child atom for all `k ≥ 3`
    and all odd `L ≥ 5 * k` (using the two 2-line cleanups from `simplified_proof_v1.md`). -/
theorem child_atom_solver_B (k L : Nat) (hk : 3 ≤ k) (hodd : L % 2 = 1) (hL : 5 * k ≤ L) :
    ChildAtomSolverHyp k L := by
  intro n' M inst hn'
  have hn0 : 0 < n' := by omega
  have hL4 : 4 * k ≤ L := by omega
  have hLpos : 0 < L := by omega
  have hglob := global_balance_star0 inst
  -- Test Trigger Condition (Step 4.1)
  cases Classical.em
      (L < k * Ctot inst ∧ ∃ v1 : Fin n', Vtight inst v1 = true ∧ L + 3 ≤ 2 * inst.bUsed v1 + Ctot inst) with
  | inr hno_trig =>
    -- No trigger: `D = setEmpty`, `W_act = Vtight inst`
    let v0 : Fin n' := ⟨0, hn0⟩
    have hvalid : IsValidDrop inst v0 setEmpty := fun _ h => by cases h
    have hrank := standard_union_full_rank inst hk hL4 hn' v0
    have ⟨y1, y, _, hy_base, hy1_le_z, hy1_le_y, hy_def⟩ :=
      dropMatroidUnion_deficit_and_base inst hk hL4 hn' v0 setEmpty hvalid hrank
    have hcard0 : setCard (setEmpty (m := M)) = 0 := setCard_setEmpty M
    apply childAtomSolution_of_dropBase inst hk hL4 hn' v0 setEmpty hvalid hrank
      (Vtight inst) y hy_base
      (fun v hv => of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1)
      (fun v hdeg hvF => by
        have hltF : decide (inst.b2FreeAt v < k - 2) = false := by
          unfold Vtight at hvF; rw [decide_eq_true hdeg, Bool.true_and] at hvF; exact hvF
        unfold b0
        cases Nat.lt_or_ge (inst.b2FreeAt v) (k - 2) with
        | inl hlt => rw [decide_eq_true hlt] at hltF; cases hltF
        | inr hge => omega)
    intro v hvW
    have hdeg : inst.vertexDeg v = L := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvW).1
    have hTC := tight_vertex_TC inst hn' hdeg
    unfold bTot at hTC
    apply lp_deg_of_nat_margin inst hLpos v0 setEmpty y1 y (dropDeficitNum inst setEmpty)
      hy1_le_z hy1_le_y hy_def v _
    have hzub := drop_z_weight_ub_general inst v0 setEmpty hvalid hdeg
    rw [hcard0] at hzub
    have hdv0 : (if v == v0 then 0 else 0) = 0 := by split <;> rfl
    rw [hdv0, Nat.mul_zero, Nat.mul_zero, Nat.add_zero] at hzub
    have heta : (if 0 < cv inst v then 1 else 0) ≤ 1 := by split <;> omega
    have hL_TLP := mul_TLP_identity k L (inst.bUsed v) (cv inst v) (if 0 < cv inst v then 1 else 0)
      hk hL4 (by omega) heta
    cases Nat.lt_or_ge L (k * Ctot inst) with
    | inr hC_le =>
      -- **Subcase I.0a:** `k * Ctot ≤ L`, so `dropDeficitNum = 0`!
      have hdef0 : dropDeficitNum inst setEmpty = 0 := by
        unfold dropDeficitNum natMax; rw [hcard0]; simp only [Nat.mul_zero, Nat.zero_add]
        have hsub0 : k * Ctot inst - L = 0 := by omega
        rw [hsub0]; rfl
      rw [hdef0, Nat.mul_zero, Nat.add_zero]
      have hcore := section4_I0a_core k L (inst.bUsed v) (cv inst v)
        (if 0 < cv inst v then 1 else 0) hk hodd hL (by omega) heta
        (fun h0 => by rw [h0]; simp)
      omega
    | inl hC_gt =>
      -- **Subcase I.0b:** `k * Ctot > L`, and no trigger gives `2 * bUsed v + Ctot ≤ L + 2`!
      have h2bC : 2 * inst.bUsed v + Ctot inst ≤ L + 2 := by
        cases Nat.lt_or_ge (2 * inst.bUsed v + Ctot inst) (L + 3) with
        | inl hlt => omega
        | inr hge => exact absurd ⟨hC_gt, v, hvW, hge⟩ hno_trig
      have hdef_eq : dropDeficitNum inst setEmpty = k * Ctot inst - L := by
        unfold dropDeficitNum; rw [hcard0, Nat.mul_zero, Nat.zero_add]
        exact natMax_eq_right (Nat.zero_le _)
      rw [hdef_eq]
      have hcore := section4_diamond_core k L (inst.bUsed v) (cv inst v)
        (if 0 < cv inst v then 1 else 0) (Ctot inst) hk hL (by omega) heta h2bC
      omega
  | inl htrig =>
    rcases htrig with ⟨hC_gt, v1, hv1_tight, htrig_v1⟩
    -- **Subcase I.1:** Trigger holds at unique `v1`!
    have hv1_deg : inst.vertexDeg v1 = L := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv1_tight).1
    have hv1_b0lt : inst.b2FreeAt v1 < k - 2 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv1_tight).2
    have hbv1_le : inst.bUsed v1 + Ctot inst ≤ L - (k - 2) := by
      have := sumFin_le_of_mem_pub (fun v => inst.bUsed v) v1; omega
    have hbv1_ge : k + 1 ≤ inst.bUsed v1 := by omega
    -- `(†)`: For every `v ≠ v1`, `2 * bUsed v + Ctot ≤ L + 1 - 2 * k`
    have hdagger : ∀ v : Fin n', v ≠ v1 → 2 * inst.bUsed v + Ctot inst + 2 * k ≤ L + 1 := by
      intro v hne
      have hsum2 := sumFin_add_two_le_pub (fun x => inst.bUsed x) hne
      omega
    -- Adaptive pre-trimming size `d = min(k - 2 - b0 v1, av v1, bUsed v1 - k)`
    let d : Nat := natMin (k - 2 - b0 inst v1) (natMin (av inst v1) (inst.bUsed v1 - k))
    have hd_le_u : d ≤ k - 2 - b0 inst v1 := natMin_le_left _ _
    have hd_le_av : d ≤ av inst v1 := Nat.le_trans (natMin_le_right _ _) (natMin_le_left _ _)
    have hd_le_bk : d ≤ inst.bUsed v1 - k := Nat.le_trans (natMin_le_right _ _) (natMin_le_right _ _)
    have ⟨D, hDsub, hDcard⟩ := exists_subset_of_card (fun h => isH0_3 inst h && inst.inc h v1) d hd_le_av
    have hvalid : IsValidDrop inst v1 D := fun h hDh => (Bool.and_eq_true _ _).mp (hDsub h hDh)
    -- Step 4.2(1): Full rank `r(M̃*) = k * (n' - 1)`
    have hrank : (dropMatroidUnion inst v1 D).rank setUniv = k * (n' - 1) := by
      cases Nat.eq_zero_or_pos d with
      | inl hd0 =>
        have hDempty : D = setEmpty := by
          funext h; exact (setCard_eq_zero_iff D).mp (by omega) h
        rw [hDempty]
        exact standard_union_full_rank inst hk hL4 hn' v1
      | inr hdpos =>
        have h2dC : 2 * d + Ctot inst ≤ L - k := by
          have : d ≤ k - 2 := by unfold b0 at hd_le_u; omega
          omega
        apply dropMatroidUnion_fullRank_of_part inst (by omega) (by omega) v1 D hvalid
        intro P hq
        let q := numParts (meetPart P)
        change 2 ≤ q at hq
        let J : Fin k → Bool := fun i => decide (numParts (P i) < q)
        have hparts_le : sumFin k (fun i => numParts (P i) - 1) + setCard J ≤ k * (q - 1) := by
          unfold setCard; rw [← sumFin_b2n_pub, ← sumFin_add_pub]
          have hle : sumFin k (fun i => (numParts (P i) - 1) + b2n (J i)) ≤ sumFin k (fun _ => q - 1) := by
            apply sumFin_le_pub; intro i
            have hle_i : numParts (P i) ≤ q := numParts_le_meetPart P i
            unfold J b2n
            cases hlt : decide (numParts (P i) < q)
            · simp; omega
            · have := of_decide_eq_true hlt; simp; omega
          rw [sumFin_const_pub, Nat.mul_comm] at hle; exact hle
        have hQ_notJ : sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) ≤
            sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
          apply sumFin_le_pub; intro i
          cases hJi : J i
          · simp only [Bool.not_false, ↓reduceIte]
            have hnotlt : ¬ (numParts (P i) < q) := fun hlt => by
              have ht : J i = true := decide_eq_true hlt; rw [ht] at hJi; cases hJi
            have hle : numParts (P i) ≤ q := numParts_le_meetPart P i
            have heq : numParts (P i) = numParts (meetPart P) := by change numParts (P i) = q; omega
            unfold eCross1
            have hcongr : (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (meetPart P) h) =
                (List.finRange M).countP (fun h => isEi inst i h && crossesPart inst.inc (P i) h) :=
              countP_congr _ (fun h _ => by rw [crossesPart_eq_meetPart_of_numParts_eq inst.inc P heq h])
            rw [hcongr]; exact Nat.le_refl _
          · exact Nat.zero_le _
        have hQ_tot : sumFin k (fun i => eCross1 inst.inc (isEi inst i) (meetPart P)) =
            eCross1 inst.inc (isQ inst) (meetPart P) := by
          unfold eCross1 isQ isEi
          rw [sumFin_eq_listSum, ← listSum_b2n_pub]
          have h1 : listSum (List.finRange k) (fun i => (List.finRange M).countP (fun h => (inst.kind h == .qEdge i) && crossesPart inst.inc (meetPart P) h)) =
              listSum (List.finRange k) (fun i => listSum (List.finRange M) (fun h => b2n ((inst.kind h == .qEdge i) && crossesPart inst.inc (meetPart P) h))) :=
            listSum_congr_pub _ (fun i _ => (listSum_b2n_pub _ _).symm)
          rw [h1, listSum_swap_pub]
          apply listSum_congr_pub; intro h _
          rw [listSum_b2n_pub]
          cases hkd : inst.kind h with
          | h0_3 | h0_2 | i0_3 =>
            simp only [AtomEdgeKind.isQEdge, Bool.false_and, b2n, Bool.false_eq_true, ↓reduceIte]
            exact countP_eq_zero_of_false _ (fun i => by rw [atomEdgeKind_beq_qEdge_iff]; rfl) _
          | qEdge j =>
            simp only [AtomEdgeKind.isQEdge, Bool.true_and]
            cases crossesPart inst.inc (meetPart P) h
            · simp only [Bool.and_false, b2n, Bool.false_eq_true, ↓reduceIte]
              exact countP_eq_zero_of_false _ (fun _ => rfl) _
            · simp only [Bool.and_true, b2n, ↓reduceIte]
              have hcongr : (List.finRange k).countP (fun i => AtomEdgeKind.qEdge j == AtomEdgeKind.qEdge i) =
                  (List.finRange k).countP (fun i => i == j) := by
                apply countP_congr; intro i _
                rw [atomEdgeKind_beq_qEdge_iff]; dsimp only
                cases hij : (i == j)
                · cases hji : (j == i)
                  · rfl
                  · rw [beq_iff_eq.mp hji, beq_self_eq_true] at hij; cases hij
                · rw [beq_iff_eq.mp hij, beq_self_eq_true]
              rw [hcongr, countP_finRange_beq]
        cases Nat.eq_or_lt_of_le hq with
        | inl hq2 =>
          have hq2' : q = 2 := hq2.symm
          rw [hq2'] at hparts_le; simp only [Nat.reduceSub, Nat.mul_one] at hparts_le
          cases Nat.eq_zero_or_pos (setCard J) with
          | inl hJ0 =>
            have hJall := (setCard_eq_zero_iff J).mp hJ0
            have hQeq : eCross1 inst.inc (isQ inst) (meetPart P) ≤ sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
              rw [← hQ_tot]
              have hcongr : sumFin k (fun i => eCross1 inst.inc (isEi inst i) (meetPart P)) =
                  sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) :=
                sumFin_congr_pub (fun i => by rw [hJall i]; rfl)
              rw [hcongr]; exact hQ_notJ
            have hcr := drop_crossing_ineq_q2 inst hn' v1 D hvalid hq2'
            rw [hDcard] at hcr; omega
          | inr hJpos =>
            have hss := cut_identity_star_star_q2 inst hq2' v1
            have hloss := drop_q2_loss inst v1 D (meetPart P)
            unfold bTot at hss
            rw [hDcard] at hloss
            omega
        | inr hq3 =>
          have hcr := drop_crossing_ineq_ge2 inst v1 D hvalid hq
          rw [hDcard] at hcr
          change (q - 1) * L ≤ _ at hcr
          have h3le : 3 * eCross1 (dropInc inst v1 D) (fun h => isH0_3 inst h && !D h) (meetPart P) +
              2 * eCross1 (dropInc inst v1 D) (fun h => isH0_2 inst h || isI0_3 inst h || D h) (meetPart P) ≤
              3 * eCross1 (dropInc inst v1 D) (isH0Plus inst) (meetPart P) := by
            unfold eCross1
            rw [← sumFin_b2n_pub, ← sumFin_b2n_pub, ← sumFin_b2n_pub,
                sumFin_eq_listSum, sumFin_eq_listSum, sumFin_eq_listSum,
                ← listSum_mul_left_pub, ← listSum_mul_left_pub, ← listSum_mul_left_pub, ← listSum_add_pub]
            apply listSum_le_pub; intro h _
            dsimp only
            unfold isH0_3 isH0_2 isI0_3 isH0Plus AtomEdgeKind.isH0Plus
            cases hkd : inst.kind h
            · dsimp only; cases D h <;> cases crossesPart (dropInc inst v1 D) (meetPart P) h <;> simp [b2n]
            · dsimp only; cases D h <;> cases crossesPart (dropInc inst v1 D) (meetPart P) h <;> simp [b2n]
            · dsimp only; cases D h <;> cases crossesPart (dropInc inst v1 D) (meetPart P) h <;> simp [b2n]
            · dsimp only
              have hDf : D h = false := by
                cases hD : D h
                · rfl
                · have h3 := (hvalid h hD).1; unfold isH0_3 at h3; rw [hkd] at h3; cases h3
              rw [hDf]; simp [b2n]
          cases Nat.eq_zero_or_pos (setCard J) with
          | inl hJ0 =>
            have hJall := (setCard_eq_zero_iff J).mp hJ0
            have hQeq : eCross1 inst.inc (isQ inst) (meetPart P) ≤ sumFin k (fun i => eCross1 inst.inc (isEi inst i) (P i)) := by
              rw [← hQ_tot]
              have hcongr : sumFin k (fun i => eCross1 inst.inc (isEi inst i) (meetPart P)) =
                  sumFin k (fun i => if !J i then eCross1 inst.inc (isEi inst i) (meetPart P) else 0) :=
                sumFin_congr_pub (fun i => by rw [hJall i]; rfl)
              rw [hcongr]; exact hQ_notJ
            have hq5 : 3 * (k * (q - 1)) + 2 * d ≤ (q - 1) * L := by
              have h1 : (q - 1) * (5 * k) ≤ (q - 1) * L := Nat.mul_le_mul_left (q - 1) hL
              have h2 : (q - 1) * (5 * k) = 3 * (k * (q - 1)) + 2 * (k * (q - 1)) := by
                have : 5 * k = 3 * k + 2 * k := by omega
                rw [this, Nat.mul_add]
                have ha : (q - 1) * (3 * k) = 3 * (k * (q - 1)) := by
                  rw [Nat.mul_comm (q - 1) (3 * k), Nat.mul_assoc, Nat.mul_comm k (q - 1)]
                have hb : (q - 1) * (2 * k) = 2 * (k * (q - 1)) := by
                  rw [Nat.mul_comm (q - 1) (2 * k), Nat.mul_assoc, Nat.mul_comm k (q - 1)]
                rw [ha, hb]
              have h3 : k ≤ k * (q - 1) := by
                have := Nat.mul_le_mul_left k (by omega : 1 ≤ q - 1); rwa [Nat.mul_one] at this
              omega
            omega
          | inr hJpos =>
            have hQle : eCross1 inst.inc (isQ inst) (meetPart P) ≤ Ctot inst := by
              unfold eCross1 Ctot
              exact countP_le_of_imp _ _ (fun h hh => ((Bool.and_eq_true _ _).mp hh).1) _
            have hq5 : 3 * (k * (q - 1)) ≤ (q - 2) * L + k := by
              have h1 : (q - 2) * (5 * k) ≤ (q - 2) * L := Nat.mul_le_mul_left (q - 2) hL
              have h2 : (q - 2) * (5 * k) + k = 3 * (k * (q - 1)) + 2 * (k * (q - 3)) := by
                have hq1 : q - 1 = (q - 3) + 2 := by omega
                have hq2 : q - 2 = (q - 3) + 1 := by omega
                rw [hq1, hq2, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
                have ha : (q - 3) * (5 * k) = 3 * (k * (q - 3)) + 2 * (k * (q - 3)) := by
                  have : 5 * k = 3 * k + 2 * k := by omega
                  rw [this, Nat.mul_add]
                  have h1' : (q - 3) * (3 * k) = 3 * (k * (q - 3)) := by
                    rw [Nat.mul_comm (q - 3) (3 * k), Nat.mul_assoc, Nat.mul_comm k (q - 3)]
                  have h2' : (q - 3) * (2 * k) = 2 * (k * (q - 3)) := by
                    rw [Nat.mul_comm (q - 3) (2 * k), Nat.mul_assoc, Nat.mul_comm k (q - 3)]
                  rw [h1', h2']
                omega
              omega
            have hql_split : (q - 2) * L + L = (q - 1) * L := by
              calc (q - 2) * L + L = (q - 2) * L + 1 * L := by rw [Nat.one_mul]
                _ = ((q - 2) + 1) * L := (Nat.add_mul _ _ _).symm
                _ = (q - 1) * L := by congr 1; omega
            omega
    -- Step 4.2(2) & Step 4.3: Deficit + LP margins
    have ⟨y1, y, _, hy_base, hy1_le_z, hy1_le_y, hy_def⟩ :=
      dropMatroidUnion_deficit_and_base inst hk hL4 hn' v1 D hvalid hrank
    have hdef_eq : dropDeficitNum inst D = k * (2 * d + Ctot inst) - L := by
      unfold dropDeficitNum; rw [hDcard]
      have hle : 2 * k * d ≤ k * (2 * d + Ctot inst) - L := by
        rw [Nat.mul_add]
        have : k * (2 * d) = 2 * k * d := by rw [← Nat.mul_assoc, Nat.mul_comm k 2]
        omega
      exact natMax_eq_right hle
    let W_act : Fin n' → Bool :=
      if b0 inst v1 + d = k - 2 then fun v => Vtight inst v && (v != v1) else Vtight inst
    apply childAtomSolution_of_dropBase inst hk hL4 hn' v1 D hvalid hrank
      W_act y hy_base
      (fun v hv => by
        unfold W_act at hv
        split at hv
        · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv).1).1
        · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).1)
      (fun v hdeg hvF => by
        cases Classical.em (v = v1) with
        | inl hvv1 =>
          subst v
          simp only [beq_self_eq_true, ↓reduceIte, hDcard]
          unfold W_act at hvF
          split at hvF
          · next heq => omega
          · next hne =>
            have hltF : decide (inst.b2FreeAt v1 < k - 2) = false := by
              unfold Vtight at hvF
              rw [decide_eq_true hv1_deg, Bool.true_and] at hvF; exact hvF
            rw [decide_eq_true hv1_b0lt] at hltF; cases hltF
        | inr hvne =>
          have hVtF : Vtight inst v = false := by
            unfold W_act at hvF
            split at hvF
            · dsimp only at hvF; rw [bne_eq_true_of_ne hvne, Bool.and_true] at hvF; exact hvF
            · exact hvF
          have hltF : decide (inst.b2FreeAt v < k - 2) = false := by
            unfold Vtight at hVtF; rw [decide_eq_true hdeg, Bool.true_and] at hVtF; exact hVtF
          unfold b0
          cases Nat.lt_or_ge (inst.b2FreeAt v) (k - 2) with
          | inl hlt => rw [decide_eq_true hlt] at hltF; cases hltF
          | inr hge => omega)
    intro v hvW
    have hdeg : inst.vertexDeg v = L := by
      unfold W_act at hvW
      split at hvW
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hvW).1).1
      · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hvW).1
    have hTC := tight_vertex_TC inst hn' hdeg
    unfold bTot at hTC
    apply lp_deg_of_nat_margin inst hLpos v1 D y1 y (dropDeficitNum inst D)
      hy1_le_z hy1_le_y hy_def v _
    rw [hdef_eq]
    have heta : (if 0 < cv inst v then 1 else 0) ≤ 1 := by split <;> omega
    have hL_TLP := mul_TLP_identity k L (inst.bUsed v) (cv inst v) (if 0 < cv inst v then 1 else 0)
      hk hL4 (by omega) heta
    have h2kdC : 2 * (k * (2 * d + Ctot inst)) = 4 * (k * d) + 2 * (k * Ctot inst) := by
      rw [Nat.mul_add, Nat.mul_add]
      have h1 : 2 * (k * (2 * d)) = 4 * (k * d) := by
        rw [← Nat.mul_assoc k 2 d, Nat.mul_comm k 2, Nat.mul_assoc 2 k d, ← Nat.mul_assoc 2 2 (k * d)]
      omega
    have hdef_sub : L ≤ k * (2 * d + Ctot inst) := by
      rw [Nat.mul_add]; omega
    cases Classical.em (v = v1) with
    | inr hvne =>
      -- **Subcase I.1(iv):** `v ≠ v1`
      have hzub := drop_z_weight_ub_general inst v1 D hvalid hdeg
      have hvv1F : (v == v1) = false := by
        cases h' : (v == v1)
        · rfl
        · exact absurd (beq_iff_eq.mp h') hvne
      rw [hvv1F] at hzub; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hzub
      have hdg := hdagger v hvne
      have hd_u : d ≤ k - 2 := by unfold b0 at hd_le_u; omega
      have hX_le : 2 * inst.bUsed v + (2 * d + Ctot inst) ≤ L + 2 := by omega
      have hcore := section4_diamond_core k L (inst.bUsed v) (cv inst v)
        (if 0 < cv inst v then 1 else 0) (2 * d + Ctot inst) hk hL (by omega) heta hX_le
      omega
    | inl hvv1 =>
      -- `v = v1`: necessarily `d ≠ k - 2 - b0 v1`, so either `d = av v1` (ii) or `d = bUsed v1 - k` (iii)!
      subst v
      have hd_ne_u : b0 inst v1 + d ≠ k - 2 := by
        intro heq
        unfold W_act at hvW; simp only [heq, ↓reduceIte, bne_self_eq_false, Bool.and_false] at hvW
        cases hvW
      have hd_min : d = av inst v1 ∨ d = inst.bUsed v1 - k := by
        unfold d natMin b0 at hd_ne_u ⊢
        by_cases h1 : k - 2 - inst.b2FreeAt v1 ≤
            (if av inst v1 ≤ inst.bUsed v1 - k then av inst v1 else inst.bUsed v1 - k)
        · simp only [h1, ↓reduceIte] at hd_ne_u; omega
        · simp only [h1, ↓reduceIte]
          split
          · exact Or.inl rfl
          · exact Or.inr rfl
      cases hd_min with
      | inl hd_av =>
        -- **Subcase I.1(ii):** `d = av v1` (`0` remaining 3-edges at `v1`)!
        have hzub := drop_z_weight_ub_no3 inst v1 D hvalid hdeg (by omega)
        rw [hDcard] at hzub
        have hcore := section4_I1_ii_core k L (inst.bUsed v1) (cv inst v1)
          (if 0 < cv inst v1 then 1 else 0) d (Ctot inst) hk hL (by omega) heta hbv1_le
        omega
      | inr hd_bk =>
        -- **Subcase I.1(iii):** `d = bUsed v1 - k`!
        have hzub := drop_z_weight_ub_general inst v1 D hvalid hdeg
        simp only [beq_self_eq_true, ↓reduceIte, hDcard] at hzub
        have hC_d : Ctot inst + 2 * inst.bUsed v1 ≤ L + 2 + d := by omega
        have hcore := section4_I1_iii_core k L (inst.bUsed v1) (cv inst v1)
          (if 0 < cv inst v1 then 1 else 0) d (Ctot inst) hk hL (by omega) heta hC_d
        omega

/-- **Claim B (`KriesellPilot.ClaimB_Stmt`):**
For every `k ≥ 3` and every finite undirected multigraph `G` with nonempty terminal set `S`,
if `λ_G(S) ≥ L_B k` (the least odd integer `≥ 5k`), then `G` admits `k` pairwise
edge-disjoint `S`-Steiner trees. -/
theorem claimB : KriesellPilot.ClaimB_Stmt := by
  intro k hk
  exact steinerPacking_of_solvers k (L_B k) hk
    (by have := L_B_ge k; omega)
    (root_atom_solver k (L_B k) hk (by have := L_B_ge k; omega))
    (child_atom_solver_B k (L_B k) hk (L_B_odd k) (L_B_ge k))

end Kriesell
