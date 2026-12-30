/-
  Kriesell/IterativeRounding.lean  (Draft: work/WS4_IterativeRounding_Proto.lean)
  Self-contained pure Lean 4.37.0 proof of Lemma 3.2 (Weighted-KLS Iterative
  Rounding on a single matroid) over exact rationals `Kriesell.Q`.

  Dependencies: `Kriesell.GraphOps`, `Kriesell.Rat`, `Kriesell.Matroid` ONLY
  (zero Mathlib, zero external packages, zero `sorry`, zero custom axioms,
  zero `native_decide`).

  Architecture:
  1. `Q` arithmetic, `sumFinQ`, `sumFin`, `listSumQ`, `listSumNat` helpers.
  2. Matrix-free linear algebra over `Vec m := Fin m → Q`: `InSpan`, `LinIndep`,
     `LA1` (`exists_nonzero_orth`), `LA2` (`linIndep_length_le`), basis dimension
     characterization, and greedy basis extension.
  3. Ray-marching `exists_vertex` on bounded rational polytopes in `[0, 1]^m`.
  4. `LoopMasked` rank projection and minimal-incomparability chain uncrossing
     for `∩, ∪`-closed tight rank sets.
  5. Unified 6-token charging contradiction + fixed-`Fin m` deletion/contraction
     recursion via `Matroid.minor`, proving `weighted_kls_rounding` (Contract 4)
     and `weighted_kls_rounding_scaled`.
-/

import Kriesell.GraphOps
import Kriesell.Rat
import Kriesell.Matroid

namespace Kriesell

open KriesellPilot

/-! ## 1. Elementary `Q`, `sumFinQ`, `sumFin`, and List-Sum Utilities -/

private theorem q_add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Q.lt_trans (Q.add_lt_add_right h1 c) (Q.add_lt_add_left h2 b)

private theorem q_add_lt_of_lt_of_le {a b c d : Q} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  Q.lt_of_lt_of_le (Q.add_lt_add_right h1 c) (Q.add_le_add_left h2 b)

private theorem q_add_lt_of_le_of_lt {a b c d : Q} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  Q.lt_of_le_of_lt (Q.add_le_add_right h1 c) (Q.add_lt_add_left h2 b)

private theorem q_add_nonneg {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) : (0 : Q) ≤ a + b := by
  have h := Q.add_le_add ha hb
  rw [Q.add_zero] at h
  exact h

private theorem q_add_pos {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) < b) : (0 : Q) < a + b := by
  have h := q_add_lt_add ha hb
  rw [Q.add_zero] at h
  exact h

private theorem q_add_pos_of_pos_of_nonneg {a b : Q} (ha : (0 : Q) < a) (hb : (0 : Q) ≤ b) :
    (0 : Q) < a + b := by
  have h := q_add_lt_of_lt_of_le ha hb
  rw [Q.add_zero] at h
  exact h

private theorem q_add_pos_of_nonneg_of_pos {a b : Q} (ha : (0 : Q) ≤ a) (hb : (0 : Q) < b) :
    (0 : Q) < a + b := by
  have h := q_add_lt_of_le_of_lt ha hb
  rw [Q.add_zero] at h
  exact h

private theorem q_neg_pos_of_neg {a : Q} (ha : a < 0) : (0 : Q) < -a := by
  have h := Q.add_lt_add_left ha (-a)
  rw [Q.neg_add_cancel, Q.add_zero] at h
  exact h

private theorem q_mul_nonpos_of_nonneg_of_nonpos {a b : Q} (ha : (0 : Q) ≤ a) (hb : b ≤ 0) :
    a * b ≤ 0 := by
  have h := Q.mul_le_mul_of_nonneg_left hb ha
  rw [Q.mul_zero] at h
  exact h

private theorem q_sub_add_cancel (a b : Q) : a - b + b = a := by
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]

private theorem q_add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]

private theorem q_add_sub_assoc (a b c : Q) : a + (b - c) = a + b - c := by
  rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc]

private theorem q_neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = a + (b + (-a + -b)) := Q.add_assoc _ _ _
      _ = a + ((-a + -b) + b) := by rw [Q.add_comm b]
      _ = a + (-a + (-b + b)) := by rw [Q.add_assoc]
      _ = a + (-a + 0) := by rw [Q.neg_add_cancel]
      _ = a + (-a) := by rw [Q.add_zero]
      _ = 0 := Q.add_neg_cancel a
  calc -(a + b)
      = -(a + b) + 0 := (Q.add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (Q.add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [Q.neg_add_cancel]
    _ = -a + -b := Q.zero_add _

private theorem q_neg_sub (a b : Q) : -(a - b) = b - a := by
  rw [Q.sub_eq_add_neg, q_neg_add, Q.neg_neg, Q.add_comm, ← Q.sub_eq_add_neg]

private theorem q_add_le_cancel_right {a b c : Q} (h : a + c ≤ b + c) : a ≤ b := by
  have h1 := Q.add_le_add_right h (-c)
  rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h1
  exact h1

private theorem q_le_of_add_le_add_left {a b c : Q} (h : c + a ≤ c + b) : a ≤ b := by
  rw [Q.add_comm c a, Q.add_comm c b] at h
  exact q_add_le_cancel_right h

private theorem q_eq_zero_of_add_eq_zero_of_nonneg {a b : Q}
    (ha : (0 : Q) ≤ a) (hb : (0 : Q) ≤ b) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  have ha0 : a ≤ 0 := by
    have h1 := Q.add_le_add_left hb a
    rw [Q.add_zero, h] at h1
    exact h1
  have hb0 : b ≤ 0 := by
    have h1 := Q.add_le_add_right ha b
    rw [Q.zero_add, h] at h1
    exact h1
  exact ⟨Q.le_antisymm ha0 ha, Q.le_antisymm hb0 hb⟩

private theorem q_ofNat_ne_zero {n : Nat} (hn : 0 < n) : Q.ofNat n ≠ 0 :=
  (Q.ne_of_lt (Q.ofNat_pos hn)).symm

/-- Fold-right sum in `Q` over an arbitrary list. -/
private def listSumQ {α : Type u} (l : List α) (f : α → Q) : Q :=
  l.foldr (fun x acc => f x + acc) 0

/-- Fold-right sum in `Nat` over an arbitrary list. -/
private def listSumNat {α : Type u} (l : List α) (f : α → Nat) : Nat :=
  l.foldr (fun x acc => f x + acc) 0

private theorem listSumQ_nil {α : Type u} (f : α → Q) : listSumQ [] f = 0 := rfl

private theorem listSumQ_cons {α : Type u} (a : α) (l : List α) (f : α → Q) :
    listSumQ (a :: l) f = f a + listSumQ l f := rfl

private theorem listSumNat_nil {α : Type u} (f : α → Nat) : listSumNat [] f = 0 := rfl

private theorem listSumNat_cons {α : Type u} (a : α) (l : List α) (f : α → Nat) :
    listSumNat (a :: l) f = f a + listSumNat l f := rfl

private theorem listSumQ_congr {α : Type u} {l : List α} {f g : α → Q}
    (h : ∀ a ∈ l, f a = g a) : listSumQ l f = listSumQ l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons, h a (List.Mem.head _),
        ih (fun b hb => h b (List.Mem.tail _ hb))]

private theorem listSumNat_congr {α : Type u} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a = g a) : listSumNat l f = listSumNat l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listSumNat_cons, listSumNat_cons, h a (List.Mem.head _),
        ih (fun b hb => h b (List.Mem.tail _ hb))]

private theorem listSumQ_zero {α : Type u} (l : List α) :
    listSumQ l (fun _ => (0 : Q)) = 0 := by
  induction l with
  | nil => rfl
  | cons _ l ih => rw [listSumQ_cons, ih, Q.add_zero]

private theorem listSumQ_add {α : Type u} (l : List α) (f g : α → Q) :
    listSumQ l (fun a => f a + g a) = listSumQ l f + listSumQ l g := by
  induction l with
  | nil => exact (Q.add_zero 0).symm
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons, listSumQ_cons, ih]
    calc (f a + g a) + (listSumQ l f + listSumQ l g)
        = f a + (g a + (listSumQ l f + listSumQ l g)) := Q.add_assoc _ _ _
      _ = f a + ((g a + listSumQ l f) + listSumQ l g) := by rw [Q.add_assoc (g a)]
      _ = f a + ((listSumQ l f + g a) + listSumQ l g) := by rw [Q.add_comm (g a)]
      _ = f a + (listSumQ l f + (g a + listSumQ l g)) := by rw [Q.add_assoc]
      _ = (f a + listSumQ l f) + (g a + listSumQ l g) := (Q.add_assoc _ _ _).symm

private theorem listSumQ_mul_left {α : Type u} (l : List α) (c : Q) (f : α → Q) :
    listSumQ l (fun a => c * f a) = c * listSumQ l f := by
  induction l with
  | nil => exact (Q.mul_zero c).symm
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons, ih, Q.left_distrib]

private theorem listSumQ_mul_right {α : Type u} (l : List α) (f : α → Q) (c : Q) :
    listSumQ l (fun a => f a * c) = listSumQ l f * c := by
  induction l with
  | nil => exact (Q.zero_mul c).symm
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons, ih, Q.right_distrib]

private theorem listSumQ_sub {α : Type u} (l : List α) (f g : α → Q) :
    listSumQ l (fun a => f a - g a) = listSumQ l f - listSumQ l g := by
  induction l with
  | nil => simp [listSumQ_nil, Q.sub_self]
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons, listSumQ_cons, ih]
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, q_neg_add]
    calc (f a + -g a) + (listSumQ l f + -listSumQ l g)
        = f a + (-g a + (listSumQ l f + -listSumQ l g)) := Q.add_assoc _ _ _
      _ = f a + ((-g a + listSumQ l f) + -listSumQ l g) := by rw [Q.add_assoc (-g a)]
      _ = f a + ((listSumQ l f + -g a) + -listSumQ l g) := by rw [Q.add_comm (-g a)]
      _ = f a + (listSumQ l f + (-g a + -listSumQ l g)) := by rw [Q.add_assoc]
      _ = (f a + listSumQ l f) + (-g a + -listSumQ l g) := (Q.add_assoc _ _ _).symm

private theorem listSumQ_le {α : Type u} {l : List α} {f g : α → Q}
    (h : ∀ a ∈ l, f a ≤ g a) : listSumQ l f ≤ listSumQ l g := by
  induction l with
  | nil => exact Q.le_refl 0
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons]
    exact Q.add_le_add (h a (List.Mem.head _)) (ih (fun b hb => h b (List.Mem.tail _ hb)))

private theorem listSumQ_nonneg {α : Type u} {l : List α} {f : α → Q}
    (h : ∀ a ∈ l, (0 : Q) ≤ f a) : (0 : Q) ≤ listSumQ l f := by
  rw [← listSumQ_zero l]
  exact listSumQ_le h

private theorem listSumQ_lt_of_le_of_exists_lt {α : Type u} {l : List α} {f g : α → Q}
    (hle : ∀ a ∈ l, f a ≤ g a) (hlt : ∃ a ∈ l, f a < g a) :
    listSumQ l f < listSumQ l g := by
  induction l with
  | nil =>
    have ⟨_, hm, _⟩ := hlt
    exact absurd hm (by simp)
  | cons a l ih =>
    rw [listSumQ_cons, listSumQ_cons]
    have ⟨b, hb, hfb⟩ := hlt
    cases hb with
    | head =>
      exact q_add_lt_of_lt_of_le hfb (listSumQ_le (fun x hx => hle x (List.Mem.tail _ hx)))
    | tail _ hb' =>
      exact q_add_lt_of_le_of_lt (hle a (List.Mem.head _))
        (ih (fun x hx => hle x (List.Mem.tail _ hx)) ⟨b, hb', hfb⟩)

private theorem listSumQ_eq_of_le_of_sum_le {α : Type u} {l : List α} {f g : α → Q}
    (hle : ∀ a ∈ l, f a ≤ g a) (hsum : listSumQ l g ≤ listSumQ l f) :
    ∀ a ∈ l, f a = g a := by
  intro a ha
  apply Q.le_antisymm (hle a ha)
  cases Q.le_total (g a) (f a) with
  | inl h => exact h
  | inr h =>
    cases Classical.em (f a = g a) with
    | inl heq => rw [heq]; exact Q.le_refl _
    | inr hne =>
      have hlt : f a < g a :=
        Q.lt_iff_le_not_le.mpr ⟨h, fun hge => hne (Q.le_antisymm h hge)⟩
      have hsum_lt := listSumQ_lt_of_le_of_exists_lt hle ⟨a, ha, hlt⟩
      exact absurd hsum (Q.lt_iff_le_not_le.mp hsum_lt).2

private theorem listSumQ_map {α : Type u} {β : Type v} (l : List α) (g : α → β) (f : β → Q) :
    listSumQ (l.map g) f = listSumQ l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, listSumQ_cons, listSumQ_cons, ih]

private theorem listSumQ_swap {α : Type u} {β : Type v} (la : List α) (lb : List β)
    (f : α → β → Q) :
    listSumQ la (fun a => listSumQ lb (fun b => f a b)) =
    listSumQ lb (fun b => listSumQ la (fun a => f a b)) := by
  induction la with
  | nil =>
    rw [listSumQ_nil]
    exact (listSumQ_zero lb).symm
  | cons a la ih =>
    rw [listSumQ_cons, ih, ← listSumQ_add]
    apply listSumQ_congr
    intro b _
    rfl

private theorem listSumQ_ofNat {α : Type u} (l : List α) (f : α → Nat) :
    listSumQ l (fun a => Q.ofNat (f a)) = Q.ofNat (listSumNat l f) := by
  induction l with
  | nil => exact Q.ofNat_zero.symm
  | cons a l ih =>
    rw [listSumQ_cons, listSumNat_cons, ih, Q.ofNat_add]

private theorem listSumNat_le_of_noDup_sub {α : Type u} [DecidableEq α]
    {l1 l2 : List α} (hnd : NoDup l1) (hsub : ∀ a ∈ l1, a ∈ l2) (f : α → Nat) :
    listSumNat l1 f ≤ listSumNat l2 f := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a l1 ih =>
    cases hnd with
    | cons hnot hnd' =>
      have ha2 : a ∈ l2 := hsub a (List.Mem.head _)
      -- Split `l2` around `a`
      have hsplit : ∀ (xs : List α), a ∈ xs →
          ∃ xs', listSumNat xs f = f a + listSumNat xs' f ∧
            ∀ b ∈ xs, b ≠ a → b ∈ xs' := by
        intro xs hxs
        induction xs with
        | nil => exact absurd hxs (by simp)
        | cons x xs' ihx =>
          cases hxs with
          | head =>
            exact ⟨xs', rfl, fun b hb hne => by
              cases hb with
              | head => exact absurd rfl hne
              | tail _ hb' => exact hb'⟩
          | tail _ hxs' =>
            have ⟨ys, hys_sum, hys_mem⟩ := ihx hxs'
            refine ⟨x :: ys, ?_, ?_⟩
            · rw [listSumNat_cons, hys_sum, listSumNat_cons]; omega
            · intro b hb hne
              cases hb with
              | head => exact List.Mem.head _
              | tail _ hb' => exact List.Mem.tail _ (hys_mem b hb' hne)
      have ⟨l2', hl2_sum, hl2_mem⟩ := hsplit l2 ha2
      have hsub' : ∀ b ∈ l1, b ∈ l2' := by
        intro b hb
        have hbne : b ≠ a := fun heq => hnot (heq ▸ hb)
        exact hl2_mem b (hsub b (List.Mem.tail _ hb)) hbne
      have hle := ih hnd' hsub'
      rw [listSumNat_cons, hl2_sum]
      omega

private theorem listSumNat_even {α : Type u} {l : List α} {f : α → Nat}
    (h : ∀ a ∈ l, f a % 2 = 0) : listSumNat l f % 2 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [listSumNat_cons]
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun b hb => h b (List.Mem.tail _ hb))
    omega

private theorem listSumNat_le {α : Type u} {l : List α} {f g : α → Nat}
    (h : ∀ a ∈ l, f a ≤ g a) : listSumNat l f ≤ listSumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a l ih =>
    rw [listSumNat_cons, listSumNat_cons]
    have h1 := h a (List.Mem.head _)
    have h2 := ih (fun b hb => h b (List.Mem.tail _ hb))
    omega

private theorem listSumNat_const {α : Type u} (l : List α) (c : Nat) :
    listSumNat l (fun _ => c) = c * l.length := by
  induction l with
  | nil => simp [listSumNat_nil]
  | cons _ l ih =>
    rw [listSumNat_cons, ih, List.length_cons, Nat.mul_succ]; omega

private theorem listSumNat_countP_mul {α : Type u} (l : List α) (p : α → Bool) (c : Nat) :
    listSumNat l (fun a => if p a then c else 0) = c * l.countP p := by
  induction l with
  | nil => simp [listSumNat_nil]
  | cons a l ih =>
    rw [listSumNat_cons, ih, countP_cons_b2n]
    unfold b2n
    cases p a <;> simp [Nat.mul_add] <;> omega

/-! ### `sumFinQ` and `sumFin` Bridges -/

private theorem sumFinQ_eq_listSumQ {m : Nat} (f : Fin m → Q) :
    sumFinQ m f = listSumQ (List.finRange m) f := rfl

private theorem sumFin_eq_listSumNat {m : Nat} (f : Fin m → Nat) :
    sumFin m f = listSumNat (List.finRange m) f := rfl

private theorem sumFinQ_succ {m : Nat} (f : Fin (m + 1) → Q) :
    sumFinQ (m + 1) f = f 0 + sumFinQ m (fun j => f j.succ) := by
  rw [sumFinQ_eq_listSumQ, List.finRange_succ, listSumQ_cons, listSumQ_map]
  rfl

private theorem sumFinQ_mul_left {m : Nat} (c : Q) (f : Fin m → Q) :
    sumFinQ m (fun i => c * f i) = c * sumFinQ m f :=
  listSumQ_mul_left (List.finRange m) c f

private theorem sumFinQ_mul_right {m : Nat} (f : Fin m → Q) (c : Q) :
    sumFinQ m (fun i => f i * c) = sumFinQ m f * c :=
  listSumQ_mul_right (List.finRange m) f c

private theorem sumFinQ_single {m : Nat} (j : Fin m) (f : Fin m → Q) :
    sumFinQ m (fun i => if i == j then f i else 0) = f j := by
  have haux : ∀ (l : List (Fin m)), NoDup l → j ∈ l →
      listSumQ l (fun i => if i == j then f i else 0) = f j := by
    intro l hnd hj
    induction l with
    | nil => exact absurd hj (by simp)
    | cons a l ih =>
      cases hnd with
      | cons hnot hnd' =>
        rw [listSumQ_cons]
        cases hj with
        | head =>
          simp only [beq_self_eq_true, ↓reduceIte]
          have hz : listSumQ l (fun i => if i == j then f i else 0) = 0 := by
            refine Eq.trans (listSumQ_congr (g := fun _ => 0) ?_) (listSumQ_zero l)
            intro x hx
            have hne : (x == j) = false := by
              cases hxj : (x == j)
              · rfl
              · exact absurd (beq_iff_eq.mp hxj ▸ hx) hnot
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
          rw [hz, Q.add_zero]
        | tail _ hj' =>
          have hne : (a == j) = false := by
            cases haj : (a == j)
            · rfl
            · exact absurd ((beq_iff_eq.mp haj).symm ▸ hj') hnot
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Q.zero_add]
          exact ih hnd' hj'
  exact haux (List.finRange m) (noDup_finRange m) (mem_finRange j)

private theorem sumSubsetQ_congr_set {m : Nat} (y : Fin m → Q) {A B : Fin m → Bool}
    (h : ∀ e, A e = B e) : sumSubsetQ y A = sumSubsetQ y B := by
  unfold sumSubsetQ
  apply sumFinQ_congr
  intro e; rw [h e]

private theorem sumSubsetQ_add_diff {m : Nat} (y : Fin m → Q) (A B : Fin m → Bool) :
    sumSubsetQ y A = sumSubsetQ y (setInter A B) + sumSubsetQ y (setDiff A B) := by
  unfold sumSubsetQ
  rw [← sumFinQ_add]
  apply sumFinQ_congr
  intro e
  unfold setInter setDiff
  cases A e <;> cases B e <;> simp [Q.add_zero, Q.zero_add]

private theorem sumSet_congr {m : Nat} {A B : Fin m → Bool} {f g : Fin m → Nat}
    (hAB : ∀ e, A e = B e) (hfg : ∀ e, A e = true → f e = g e) :
    sumSet A f = sumSet B g := by
  unfold sumSet
  rw [sumFin_eq_listSumNat, sumFin_eq_listSumNat]
  apply listSumNat_congr
  intro e _
  rw [← hAB e]
  cases hAe : A e
  · rfl
  · exact hfg e hAe

private theorem sumSet_le_of_sub {m : Nat} {A B : Fin m → Bool} (hsub : setSub A B)
    (f : Fin m → Nat) : sumSet A f ≤ sumSet B f := by
  unfold sumSet
  rw [sumFin_eq_listSumNat, sumFin_eq_listSumNat]
  apply listSumNat_le
  intro e _
  cases hAe : A e
  · exact Nat.zero_le _
  · rw [hsub e hAe]; exact Nat.le_refl _

private theorem sumSet_union_of_disj {m : Nat} {A B : Fin m → Bool}
    (hdisj : ∀ e, A e = true → B e = false) (f : Fin m → Nat) :
    sumSet (setUnion A B) f = sumSet A f + sumSet B f := by
  unfold sumSet
  have haux : ∀ (l : List (Fin m)),
      listSumNat l (fun e => if setUnion A B e then f e else 0) =
      listSumNat l (fun e => if A e then f e else 0) +
      listSumNat l (fun e => if B e then f e else 0) := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      rw [listSumNat_cons, listSumNat_cons, listSumNat_cons, ih]
      unfold setUnion
      cases hAe : A e
      · cases B e <;> simp <;> omega
      · rw [hdisj e hAe]; simp; omega
  exact haux (List.finRange m)

private theorem sumSet_empty_eq_zero {m : Nat} {A : Fin m → Bool}
    (h : ∀ e, A e = false) (f : Fin m → Nat) : sumSet A f = 0 := by
  unfold sumSet
  have haux : ∀ (l : List (Fin m)), listSumNat l (fun e => if A e then f e else 0) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih => rw [listSumNat_cons, h e, ih]; rfl
  exact haux (List.finRange m)

/-! ## 2. Matrix-Free Linear Algebra over `Vec m := Fin m → Q` -/

private abbrev Vec (m : Nat) := Fin m → Q

private def dot {m : Nat} (u v : Vec m) : Q :=
  sumFinQ m (fun i => u i * v i)

private def stdBasis {m : Nat} (j : Fin m) : Vec m :=
  fun i => if i == j then 1 else 0

private def chi {m : Nat} (A : Fin m → Bool) : Vec m :=
  fun i => if A i then 1 else 0

private def negVec {m : Nat} (v : Vec m) : Vec m :=
  fun i => -v i

private theorem dot_comm {m : Nat} (u v : Vec m) : dot u v = dot v u := by
  unfold dot
  apply sumFinQ_congr
  intro i; exact Q.mul_comm _ _

private theorem dot_zero_left {m : Nat} (v : Vec m) : dot (fun _ => 0) v = 0 := by
  unfold dot
  rw [sumFinQ_eq_listSumQ]
  exact Eq.trans (listSumQ_congr (g := fun _ => 0) (fun i _ => Q.zero_mul (v i)))
    (listSumQ_zero (List.finRange m))

private theorem dot_add_left {m : Nat} (u v w : Vec m) :
    dot (fun i => u i + v i) w = dot u w + dot v w := by
  unfold dot
  rw [← sumFinQ_add]
  apply sumFinQ_congr
  intro i; exact Q.right_distrib _ _ _

private theorem dot_add_right {m : Nat} (u v w : Vec m) :
    dot u (fun i => v i + w i) = dot u v + dot u w := by
  rw [dot_comm, dot_add_left, dot_comm v u, dot_comm w u]

private theorem dot_smul_left {m : Nat} (c : Q) (u v : Vec m) :
    dot (fun i => c * u i) v = c * dot u v := by
  unfold dot
  rw [← sumFinQ_mul_left]
  apply sumFinQ_congr
  intro i; exact Q.mul_assoc _ _ _

private theorem dot_smul_right {m : Nat} (c : Q) (u v : Vec m) :
    dot u (fun i => c * v i) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

private theorem dot_neg_left {m : Nat} (u v : Vec m) : dot (negVec u) v = -dot u v := by
  have h : negVec u = fun i => (-(1 : Q)) * u i := by
    funext i; unfold negVec; rw [Q.neg_mul, Q.one_mul]
  rw [h, dot_smul_left, Q.neg_mul, Q.one_mul]

private theorem dot_neg_right {m : Nat} (u v : Vec m) : dot u (negVec v) = -dot u v := by
  rw [dot_comm, dot_neg_left, dot_comm]

private theorem dot_stdBasis_left {m : Nat} (j : Fin m) (v : Vec m) :
    dot (stdBasis j) v = v j := by
  unfold dot stdBasis
  have hcongr : sumFinQ m (fun i => (if i == j then (1 : Q) else 0) * v i) =
      sumFinQ m (fun i => if i == j then v i else 0) := by
    apply sumFinQ_congr
    intro i
    split
    · exact Q.one_mul _
    · exact Q.zero_mul _
  rw [hcongr]
  exact sumFinQ_single j v

private theorem dot_chi_left {m : Nat} (A : Fin m → Bool) (v : Vec m) :
    dot (chi A) v = sumSubsetQ v A := by
  unfold dot chi sumSubsetQ
  apply sumFinQ_congr
  intro i
  cases A i
  · exact Q.zero_mul _
  · exact Q.one_mul _

private theorem dot_self_pos {m : Nat} {d : Vec m} (hd : ∃ i : Fin m, d i ≠ 0) :
    (0 : Q) < dot d d := by
  unfold dot
  rw [sumFinQ_eq_listSumQ, ← listSumQ_zero (List.finRange m)]
  have ⟨i0, hi0⟩ := hd
  exact listSumQ_lt_of_le_of_exists_lt
    (fun i _ => Q.sq_nonneg (d i))
    ⟨i0, mem_finRange i0, Q.sq_pos_of_ne_zero hi0⟩

/-- Membership in the linear span of a list of vectors over `Q`. -/
private inductive InSpan {m : Nat} : List (Vec m) → Vec m → Prop where
  | zero (B : List (Vec m)) : InSpan B (fun _ => 0)
  | add_smul {B : List (Vec m)} {v w : Vec m} (c : Q) :
      v ∈ B → InSpan B w → InSpan B (fun j => c * v j + w j)

/-- Linear independence of a list of vectors over `Q`. -/
private inductive LinIndep {m : Nat} : List (Vec m) → Prop where
  | nil : LinIndep []
  | cons {v : Vec m} {B : List (Vec m)} :
      ¬ InSpan B v → LinIndep B → LinIndep (v :: B)

private theorem inSpan_congr {m : Nat} {B : List (Vec m)} {u v : Vec m}
    (h : ∀ j, u j = v j) (hu : InSpan B u) : InSpan B v := by
  have heq : u = v := funext h
  exact heq ▸ hu

private theorem inSpan_mem {m : Nat} {B : List (Vec m)} {v : Vec m} (hv : v ∈ B) :
    InSpan B v := by
  apply inSpan_congr (u := fun j => (1 : Q) * v j + 0)
  · intro j; rw [Q.one_mul, Q.add_zero]
  · exact InSpan.add_smul 1 hv (InSpan.zero B)

private theorem inSpan_smul {m : Nat} {B : List (Vec m)} {u : Vec m} (c : Q)
    (hu : InSpan B u) : InSpan B (fun j => c * u j) := by
  induction hu with
  | zero =>
    apply inSpan_congr (u := fun _ => 0)
    · intro _; exact (Q.mul_zero c).symm
    · exact InSpan.zero B
  | @add_smul v w a hv _ ih =>
    apply inSpan_congr (u := fun j => (c * a) * v j + c * w j)
    · intro j; rw [Q.left_distrib, Q.mul_assoc]
    · exact InSpan.add_smul (c * a) hv ih

private theorem inSpan_add {m : Nat} {B : List (Vec m)} {u v : Vec m}
    (hu : InSpan B u) (hv : InSpan B v) : InSpan B (fun j => u j + v j) := by
  induction hu with
  | zero =>
    apply inSpan_congr (u := v)
    · intro j; exact (Q.zero_add (v j)).symm
    · exact hv
  | @add_smul b w a hb _ ih =>
    apply inSpan_congr (u := fun j => a * b j + (w j + v j))
    · intro j; exact (Q.add_assoc _ _ _).symm
    · exact InSpan.add_smul a hb ih

private theorem inSpan_neg {m : Nat} {B : List (Vec m)} {u : Vec m}
    (hu : InSpan B u) : InSpan B (negVec u) := by
  apply inSpan_congr (u := fun j => (-(1 : Q)) * u j)
  · intro j; unfold negVec; rw [Q.neg_mul, Q.one_mul]
  · exact inSpan_smul (-(1 : Q)) hu

private theorem inSpan_sub {m : Nat} {B : List (Vec m)} {u v : Vec m}
    (hu : InSpan B u) (hv : InSpan B v) : InSpan B (fun j => u j - v j) := by
  apply inSpan_congr (u := fun j => u j + (-v j))
  · intro j; exact (Q.sub_eq_add_neg _ _).symm
  · exact inSpan_add hu (inSpan_neg hv)

private theorem inSpan_mono {m : Nat} {B1 B2 : List (Vec m)} {u : Vec m}
    (hsub : ∀ x ∈ B1, x ∈ B2) (hu : InSpan B1 u) : InSpan B2 u := by
  induction hu with
  | zero => exact InSpan.zero B2
  | add_smul c hv _ ih => exact InSpan.add_smul c (hsub _ hv) ih

private theorem inSpan_trans {m : Nat} {B1 B2 : List (Vec m)} {u : Vec m}
    (hB : ∀ x ∈ B1, InSpan B2 x) (hu : InSpan B1 u) : InSpan B2 u := by
  induction hu with
  | zero => exact InSpan.zero B2
  | add_smul c hv _ ih => exact inSpan_add (inSpan_smul c (hB _ hv)) ih

private theorem inSpan_nil_eq_zero {m : Nat} {u : Vec m} (hu : InSpan [] u) :
    ∀ j, u j = 0 := by
  induction hu with
  | zero => intro _; rfl
  | add_smul _ hv _ _ => exact absurd hv (by simp)

private theorem inSpan_orth_zero {m : Nat} {B : List (Vec m)} {u d : Vec m}
    (hB : ∀ b ∈ B, dot b d = 0) (hu : InSpan B u) : dot u d = 0 := by
  induction hu with
  | zero => exact dot_zero_left d
  | add_smul c hv _ ih =>
    rw [dot_add_left, dot_smul_left, hB _ hv, Q.mul_zero, ih, Q.add_zero]

private theorem inSpan_zero_at {m : Nat} {B : List (Vec m)} {u : Vec m} (j : Fin m)
    (hB : ∀ b ∈ B, b j = 0) (hu : InSpan B u) : u j = 0 := by
  induction hu with
  | zero => rfl
  | add_smul c hv _ ih => dsimp only; rw [hB _ hv, Q.mul_zero, ih, Q.add_zero]

private theorem inSpan_cons_elim {m : Nat} {v : Vec m} {B : List (Vec m)} {u : Vec m}
    (hu : InSpan (v :: B) u) :
    ∃ c : Q, InSpan B (fun j => u j - c * v j) := by
  induction hu with
  | zero =>
    refine ⟨0, ?_⟩
    apply inSpan_congr (u := fun _ => 0)
    · intro j; rw [Q.zero_mul, Q.sub_self]
    · exact InSpan.zero B
  | @add_smul b w a hb _ ih =>
    have ⟨c, hc⟩ := ih
    cases hb with
    | head =>
      refine ⟨a + c, ?_⟩
      apply inSpan_congr (u := fun j => w j - c * v j)
      · intro j
        dsimp only
        rw [Q.right_distrib, Q.sub_eq_add_neg, Q.sub_eq_add_neg, q_neg_add]
        calc (w j + - (c * v j))
            = 0 + (w j + -(c * v j)) := (Q.zero_add _).symm
          _ = (a * v j + -(a * v j)) + (w j + -(c * v j)) := by rw [Q.add_neg_cancel]
          _ = a * v j + (-(a * v j) + (w j + -(c * v j))) := Q.add_assoc _ _ _
          _ = a * v j + ((w j + -(c * v j)) + -(a * v j)) := by rw [Q.add_comm (-(a * v j))]
          _ = a * v j + (w j + (-(c * v j) + -(a * v j))) := by rw [Q.add_assoc]
          _ = a * v j + (w j + (-(a * v j) + -(c * v j))) := by rw [Q.add_comm (-(c * v j))]
          _ = (a * v j + w j) + (-(a * v j) + -(c * v j)) := (Q.add_assoc _ _ _).symm
      · exact hc
    | tail _ hb' =>
      refine ⟨c, ?_⟩
      apply inSpan_congr (u := fun j => a * b j + (w j - c * v j))
      · intro j; exact q_add_sub_assoc _ _ _
      · exact InSpan.add_smul a hb' hc

private theorem linIndep_swap {m : Nat} {a b : Vec m} {rest : List (Vec m)}
    (h : LinIndep (a :: b :: rest)) : LinIndep (b :: a :: rest) := by
  cases h with
  | cons ha hbr =>
    cases hbr with
    | cons hb hr =>
      refine LinIndep.cons ?_ (LinIndep.cons (fun h' => ha (inSpan_mono (fun x hx => List.Mem.tail _ hx) h')) hr)
      intro hba
      have ⟨c, hc⟩ := inSpan_cons_elim hba
      cases Classical.em (c = 0) with
      | inl hc0 =>
        apply hb
        apply inSpan_congr (u := fun j => b j - c * a j)
        · intro j; rw [hc0, Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
        · exact hc
      | inr hcne =>
        apply ha
        have h1 : InSpan (b :: rest) (fun j => b j - (b j - c * a j)) :=
          inSpan_sub (inSpan_mem (List.Mem.head _))
            (inSpan_mono (fun x hx => List.Mem.tail _ hx) hc)
        have h2 : InSpan (b :: rest) (fun j => Q.inv c * (b j - (b j - c * a j))) :=
          inSpan_smul (Q.inv c) h1
        apply inSpan_congr (u := fun j => Q.inv c * (b j - (b j - c * a j)))
        · intro j
          rw [Q.sub_eq_add_neg, q_neg_sub, Q.add_comm (b j),
              q_sub_add_cancel, ← Q.mul_assoc, Q.inv_mul_cancel hcne, Q.one_mul]
        · exact h2

/-- Bubble an element of a linearly independent list to the front. -/
private theorem linIndep_bubble {m : Nat} {B : List (Vec m)} (h : LinIndep B)
    {v0 : Vec m} (hv0 : v0 ∈ B) :
    ∃ B' : List (Vec m), B'.length + 1 = B.length ∧ LinIndep (v0 :: B') ∧
      (∀ x ∈ B', x ∈ B) ∧ (∀ x ∈ B, x = v0 ∨ x ∈ B') := by
  induction B with
  | nil => exact absurd hv0 (by simp)
  | cons a rest ih =>
    cases hv0 with
    | head =>
      exact ⟨rest, rfl, h,
        fun x hx => List.Mem.tail _ hx,
        fun x hx => by
          cases hx with
          | head => exact Or.inl rfl
          | tail _ hx' => exact Or.inr hx'⟩
    | tail _ hv0' =>
      cases h with
      | cons ha hrest =>
        have ⟨B', hlen, hlin', hsub', hmem'⟩ := ih hrest hv0'
        have hlin_ab : LinIndep (a :: v0 :: B') := by
          refine LinIndep.cons ?_ hlin'
          intro hspan
          apply ha
          apply inSpan_trans (B1 := v0 :: B')
          · intro x hx
            cases hx with
            | head => exact inSpan_mem hv0'
            | tail _ hx' => exact inSpan_mem (hsub' x hx')
          · exact hspan
        refine ⟨a :: B', by simp [hlen], linIndep_swap hlin_ab, ?_, ?_⟩
        · intro x hx
          cases hx with
          | head => exact List.Mem.head _
          | tail _ hx' => exact List.Mem.tail _ (hsub' x hx')
        · intro x hx
          cases hx with
          | head => exact Or.inr (List.Mem.head _)
          | tail _ hx' =>
            cases hmem' x hx' with
            | inl hxv => exact Or.inl hxv
            | inr hxb => exact Or.inr (List.Mem.tail _ hxb)

/-- Disjointness of spans for a split of a linearly independent list. -/
private theorem linIndep_disj_span {m : Nat} {A B : List (Vec m)}
    (h : LinIndep (A ++ B)) {u : Vec m} (huA : InSpan A u) (huB : InSpan B u) :
    ∀ j, u j = 0 := by
  induction A generalizing u with
  | nil => exact inSpan_nil_eq_zero huA
  | cons a A' ih =>
    rw [List.cons_append] at h
    cases h with
    | cons hnot hrest =>
      have ⟨c, hc⟩ := inSpan_cons_elim huA
      cases Classical.em (c = 0) with
      | inl hc0 =>
        have huA' : InSpan A' u := by
          apply inSpan_congr (u := fun j => u j - c * a j)
          · intro j; rw [hc0, Q.zero_mul, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
          · exact hc
        exact ih hrest huA' huB
      | inr hcne =>
        exfalso
        apply hnot
        have h1 : InSpan (A' ++ B) u :=
          inSpan_mono (fun x hx => List.mem_append_right A' hx) huB
        have h2 : InSpan (A' ++ B) (fun j => u j - c * a j) :=
          inSpan_mono (fun x hx => List.mem_append_left B hx) hc
        have h3 : InSpan (A' ++ B) (fun j => Q.inv c * (u j - (u j - c * a j))) :=
          inSpan_smul (Q.inv c) (inSpan_sub h1 h2)
        apply inSpan_congr (u := fun j => Q.inv c * (u j - (u j - c * a j)))
        · intro j
          rw [Q.sub_eq_add_neg, q_neg_sub, Q.add_comm (u j),
              q_sub_add_cancel, ← Q.mul_assoc, Q.inv_mul_cancel hcne, Q.one_mul]
        · exact h3

private theorem fin_succ_cases {m : Nat} {P : Fin (m + 1) → Prop}
    (h0 : P 0) (hs : ∀ j : Fin m, P j.succ) (i : Fin (m + 1)) : P i := by
  by_cases h : i.val = 0
  · have hi : i = 0 := Fin.ext h
    rw [hi]; exact h0
  · let j : Fin m := ⟨i.val - 1, by omega⟩
    have hi : j.succ = i := Fin.ext (by simp [j]; omega)
    rw [← hi]; exact hs j

private def tailVec {m : Nat} (v : Vec (m + 1)) : Vec m :=
  fun j => v j.succ

private def consVec {m : Nat} (d0 : Q) (d' : Vec m) : Vec (m + 1) :=
  fun i => if h : i.val = 0 then d0 else d' ⟨i.val - 1, by omega⟩

private theorem consVec_zero {m : Nat} (d0 : Q) (d' : Vec m) :
    consVec d0 d' 0 = d0 := by
  unfold consVec; simp

private theorem consVec_succ {m : Nat} (d0 : Q) (d' : Vec m) (j : Fin m) :
    consVec d0 d' j.succ = d' j := by
  unfold consVec
  have hne : (j.succ).val ≠ 0 := by simp
  simp only [hne, ↓reduceDIte]
  congr 1

private theorem inSpan_lift_zero0 {m : Nat} {B : List (Vec (m + 1))}
    (hB0 : ∀ b ∈ B, b 0 = 0) {w : Vec m} (hw : InSpan (B.map tailVec) w) :
    ∀ {u : Vec (m + 1)}, u 0 = 0 → (∀ j : Fin m, u j.succ = w j) → InSpan B u := by
  induction hw with
  | zero =>
    intro u hu0 hus
    apply inSpan_congr (u := fun _ => 0)
    · intro i
      exact fin_succ_cases (P := fun k => (0 : Q) = u k) hu0.symm (fun j => (hus j).symm) i
    · exact InSpan.zero B
  | @add_smul v w' c hv _ ih =>
    intro u hu0 hus
    have ⟨b, hb, hbv⟩ := List.mem_map.mp hv
    let u' : Vec (m + 1) := fun i => u i - c * b i
    have hu'0 : u' 0 = 0 := by
      show u 0 - c * b 0 = 0
      rw [hu0, hB0 b hb, Q.mul_zero, Q.sub_self]
    have hu's : ∀ j : Fin m, u' j.succ = w' j := by
      intro j
      show u j.succ - c * b j.succ = w' j
      have hbvj : b j.succ = v j := congrFun hbv j
      rw [hus j, hbvj]; dsimp only; rw [Q.add_comm, q_add_sub_cancel]
    have hsp' : InSpan B u' := ih hu'0 hu's
    apply inSpan_congr (u := fun i => c * b i + u' i)
    · intro i
      show c * b i + (u i - c * b i) = u i
      rw [Q.add_comm, q_sub_add_cancel]
    · exact InSpan.add_smul c hb hsp'

/-- Remove one occurrence of an element from a list. -/
private theorem list_extract_mem {α : Type u} {l : List α} {a : α} (ha : a ∈ l) :
    ∃ l' : List α, l'.length + 1 = l.length ∧ (∀ x ∈ l, x = a ∨ x ∈ l') ∧ (∀ x ∈ l', x ∈ l) := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons b rest ih =>
    cases ha with
    | head =>
      exact ⟨rest, rfl,
        fun x hx => by
          cases hx with
          | head => exact Or.inl rfl
          | tail _ hx' => exact Or.inr hx',
        fun x hx => List.Mem.tail _ hx⟩
    | tail _ ha' =>
      have ⟨l', hlen, h1, h2⟩ := ih ha'
      refine ⟨b :: l', by simp [hlen], ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ hx' =>
          cases h1 x hx' with
          | inl hxa => exact Or.inl hxa
          | inr hxl => exact Or.inr (List.Mem.tail _ hxl)
      · intro x hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hx' => exact List.Mem.tail _ (h2 x hx')

/-- LA1 (Nullspace Existence): Fewer than `m` rows in `Vec m` admit a nonzero orthogonal vector. -/
private theorem exists_nonzero_orth :
    ∀ {m : Nat} (B : List (Vec m)), B.length < m →
      ∃ d : Vec m, (∃ i : Fin m, d i ≠ 0) ∧ ∀ b ∈ B, dot b d = 0
  | 0, _, hlt => absurd hlt (Nat.not_lt_zero _)
  | m + 1, B, hlt => by
    cases Classical.em (∃ b0 ∈ B, b0 0 ≠ 0) with
    | inr hzero =>
      refine ⟨stdBasis 0, ⟨0, by unfold stdBasis; simp [Q.one_ne_zero]⟩, ?_⟩
      intro b hb
      rw [dot_comm, dot_stdBasis_left]
      cases Classical.em (b 0 = 0) with
      | inl h0 => exact h0
      | inr hne => exact absurd ⟨b, hb, hne⟩ hzero
    | inl hex =>
      rcases hex with ⟨b0, hb0, hb0ne⟩
      have ⟨B', hlen', hmem', _⟩ := list_extract_mem hb0
      let elimVec : Vec (m + 1) → Vec m :=
        fun v j => v j.succ - (v 0 / b0 0) * b0 j.succ
      have hlen_elim : (B'.map elimVec).length < m := by
        rw [List.length_map]; omega
      have ⟨d', ⟨j0, hj0ne⟩, hd'orth⟩ := exists_nonzero_orth (B'.map elimVec) hlen_elim
      let S : Q := sumFinQ m (fun j => b0 j.succ * d' j)
      let d0 : Q := (-S) / b0 0
      let d : Vec (m + 1) := consVec d0 d'
      refine ⟨d, ⟨j0.succ, by rw [show d j0.succ = d' j0 from consVec_succ d0 d' j0]; exact hj0ne⟩, ?_⟩
      have hdot_b0 : dot b0 d = 0 := by
        unfold dot
        rw [sumFinQ_succ]
        have hd0_eq : d 0 = (-S) / b0 0 := consVec_zero d0 d'
        have htail_eq : sumFinQ m (fun j => b0 j.succ * d j.succ) = S := by
          apply sumFinQ_congr
          intro j; dsimp only [d]; rw [consVec_succ]
        rw [hd0_eq, htail_eq, Q.div_mul_cancel hb0ne, Q.neg_add_cancel]
      intro b hb
      cases hmem' b hb with
      | inl hbb0 => rw [hbb0]; exact hdot_b0
      | inr hbB' =>
        have horth_elim : dot (elimVec b) d' = 0 :=
          hd'orth (elimVec b) (List.mem_map_of_mem hbB')
        have hrel : dot b d = dot (elimVec b) d' := by
          unfold dot
          rw [sumFinQ_succ]
          have hd0_eq : d 0 = (-S) / b0 0 := consVec_zero d0 d'
          have htail_eq : sumFinQ m (fun j => b j.succ * d j.succ) =
              sumFinQ m (fun j => b j.succ * d' j) := by
            apply sumFinQ_congr; intro j; dsimp only [d]; rw [consVec_succ]
          rw [hd0_eq, htail_eq]
          have hfirst : b 0 * ((-S) / b0 0) = -((b 0 / b0 0) * S) := by
            rw [Q.div_eq_mul_inv (-S), Q.neg_mul, Q.mul_neg,
                Q.mul_comm S (Q.inv (b0 0)), ← Q.mul_assoc, ← Q.div_eq_mul_inv]
          have hright : sumFinQ m (fun j => elimVec b j * d' j) =
              sumFinQ m (fun j => b j.succ * d' j) - (b 0 / b0 0) * S := by
            have hcongr : sumFinQ m (fun j => elimVec b j * d' j) =
                sumFinQ m (fun j => b j.succ * d' j - (b 0 / b0 0) * (b0 j.succ * d' j)) := by
              apply sumFinQ_congr
              intro j
              show (b j.succ - (b 0 / b0 0) * b0 j.succ) * d' j =
                b j.succ * d' j - (b 0 / b0 0) * (b0 j.succ * d' j)
              rw [Q.sub_mul, Q.mul_assoc]
            rw [hcongr, sumFinQ_sub, sumFinQ_mul_left]
          rw [hfirst, hright, Q.sub_eq_add_neg, Q.add_comm]
        rw [hrel, horth_elim]

/-- LA2 (Dimension Upper Bound): Every linearly independent list in `Vec m` has length `≤ m`. -/
private theorem linIndep_length_le :
    ∀ {m : Nat} (B : List (Vec m)), LinIndep B → B.length ≤ m
  | 0, [], _ => Nat.le_refl 0
  | 0, v :: bs, h => by
    exfalso
    cases h with
    | cons hnot _ =>
      apply hnot
      apply inSpan_congr (u := fun _ => 0)
      · intro i; exact Fin.elim0 i
      · exact InSpan.zero bs
  | m + 1, B, hlin => by
    cases Classical.em (∃ v0 ∈ B, v0 0 ≠ 0) with
    | inr hzero =>
      have hB0 : ∀ b ∈ B, b 0 = 0 := by
        intro b hb
        cases Classical.em (b 0 = 0) with
        | inl h0 => exact h0
        | inr hne => exact absurd ⟨b, hb, hne⟩ hzero
      have hlin_tail : ∀ (L : List (Vec (m + 1))), (∀ b ∈ L, b 0 = 0) →
          LinIndep L → LinIndep (L.map tailVec) := by
        intro L hL0 hL
        induction L with
        | nil => exact LinIndep.nil
        | cons a rest ih =>
          cases hL with
          | cons ha hrest =>
            rw [List.map_cons]
            refine LinIndep.cons ?_ (ih (fun b hb => hL0 b (List.Mem.tail _ hb)) hrest)
            intro hsp
            exact ha (inSpan_lift_zero0 (fun b hb => hL0 b (List.Mem.tail _ hb))
              hsp (hL0 a (List.Mem.head _)) (fun _ => rfl))
      have hle := linIndep_length_le (B.map tailVec) (hlin_tail B hB0 hlin)
      rw [List.length_map] at hle
      omega
    | inl hex =>
      rcases hex with ⟨v0, hv0, hv0ne⟩
      have ⟨B', hlen', hlin', _, _⟩ := linIndep_bubble hlin hv0
      let elimVec : Vec (m + 1) → Vec m :=
        fun v j => v j.succ - (v 0 / v0 0) * v0 j.succ
      let liftElim : Vec (m + 1) → Vec (m + 1) :=
        fun v i => v i - (v 0 / v0 0) * v0 i
      have hlift0 : ∀ v : Vec (m + 1), liftElim v 0 = 0 := by
        intro v
        show v 0 - (v 0 / v0 0) * v0 0 = 0
        rw [Q.mul_div_cancel hv0ne, Q.sub_self]
      have hlin_elim : ∀ (L : List (Vec (m + 1))), LinIndep (v0 :: L) →
          LinIndep (L.map elimVec) := by
        intro L hL
        induction L with
        | nil => exact LinIndep.nil
        | cons a rest ih =>
          have hswap : LinIndep (a :: v0 :: rest) := linIndep_swap hL
          cases hswap with
          | cons ha hvr =>
            rw [List.map_cons]
            refine LinIndep.cons ?_ (ih hvr)
            intro hsp
            have hmap_eq : rest.map elimVec = (rest.map liftElim).map tailVec := by
              rw [List.map_map]; rfl
            rw [hmap_eq] at hsp
            have hsp_lift : InSpan (rest.map liftElim) (liftElim a) :=
              inSpan_lift_zero0
                (fun b hb => by
                  have ⟨r, _, hrb⟩ := List.mem_map.mp hb
                  rw [← hrb]; exact hlift0 r)
                hsp (hlift0 a) (fun _ => rfl)
            have hsp_vr : InSpan (v0 :: rest) (liftElim a) := by
              apply inSpan_trans (B1 := rest.map liftElim) _ hsp_lift
              intro b hb
              have ⟨r, hr, hrb⟩ := List.mem_map.mp hb
              rw [← hrb]
              exact inSpan_sub (inSpan_mem (List.Mem.tail _ hr))
                (inSpan_smul (r 0 / v0 0) (inSpan_mem (List.Mem.head _)))
            have ha_in : InSpan (v0 :: rest) a := by
              have hadd := inSpan_add hsp_vr
                (inSpan_smul (a 0 / v0 0) (inSpan_mem (List.Mem.head _)))
              apply inSpan_congr (u := fun i => liftElim a i + (a 0 / v0 0) * v0 i) _ hadd
              intro i
              show a i - (a 0 / v0 0) * v0 i + (a 0 / v0 0) * v0 i = a i
              exact q_sub_add_cancel _ _
            exact ha ha_in
      have hle := linIndep_length_le (B'.map elimVec) (hlin_elim B' hlin')
      rw [List.length_map] at hle
      omega

private theorem spans_of_linIndep_eq_m {m : Nat} {B : List (Vec m)}
    (hlin : LinIndep B) (hlen : B.length = m) (u : Vec m) : InSpan B u := by
  cases Classical.em (InSpan B u) with
  | inl h => exact h
  | inr hnot =>
    have hle := linIndep_length_le (u :: B) (LinIndep.cons hnot hlin)
    rw [List.length_cons, hlen] at hle
    omega

private theorem length_eq_m_of_linIndep_spans {m : Nat} {B : List (Vec m)}
    (hlin : LinIndep B) (hspan : ∀ u : Vec m, InSpan B u) : B.length = m := by
  have hle := linIndep_length_le B hlin
  cases Nat.lt_or_eq_of_le hle with
  | inr heq => exact heq
  | inl hlt =>
    exfalso
    have ⟨d, hdne, hdorth⟩ := exists_nonzero_orth B hlt
    have hd0 : dot d d = 0 := inSpan_orth_zero hdorth (hspan d)
    have hdpos : (0 : Q) < dot d d := dot_self_pos hdne
    exact Q.ne_of_lt hdpos hd0.symm

/-- Greedily prepend linearly independent elements from `cand` onto `base`,
    preserving `NoDup` and spanning all of `cand`. -/
private theorem greedy_extend_basis {m : Nat} {α : Type u}
    (row : α → Vec m) (base : List (Vec m)) (hbase : LinIndep base) :
    ∀ (cand : List α), NoDup cand →
      ∃ sub : List α, NoDup sub ∧ (∀ a ∈ sub, a ∈ cand) ∧
        LinIndep (sub.map row ++ base) ∧
        (∀ a ∈ cand, InSpan (sub.map row ++ base) (row a))
  | [], _ =>
    ⟨[], .nil, (fun _ h => by cases h), hbase, (fun _ h => by cases h)⟩
  | a :: rest, .cons hnot hnd => by
    have ⟨sub, hnd_sub, hsub_mem, hlin_sub, hspan_sub⟩ := greedy_extend_basis row base hbase rest hnd
    cases Classical.em (InSpan (sub.map row ++ base) (row a)) with
    | inl hin =>
      refine ⟨sub, hnd_sub, fun x hx => List.Mem.tail _ (hsub_mem x hx), hlin_sub, ?_⟩
      intro x hx
      cases hx with
      | head => exact hin
      | tail _ hx' => exact hspan_sub x hx'
    | inr hnot_in =>
      refine ⟨a :: sub, .cons (fun ha => hnot (hsub_mem a ha)) hnd_sub, ?_, ?_, ?_⟩
      · intro x hx
        cases hx with
        | head => exact List.Mem.head _
        | tail _ hx' => exact List.Mem.tail _ (hsub_mem x hx')
      · rw [List.map_cons, List.cons_append]
        exact LinIndep.cons hnot_in hlin_sub
      · intro x hx
        rw [List.map_cons, List.cons_append]
        cases hx with
        | head => exact inSpan_mem (List.Mem.head _)
        | tail _ hx' =>
          exact inSpan_mono (fun v hv => List.Mem.tail _ hv) (hspan_sub x hx')


/-! ## 3. Ray-Marching Vertex Existence on Bounded Polytopes in `[0, 1]^m` -/

private theorem list_min_Q {α : Type u} (f : α → Q) :
    ∀ (l : List α), l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, f a ≤ f b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.Mem.head _, fun b hb => by
      cases hb with
      | head => exact Q.le_refl _
      | tail _ h => cases h⟩
  | a :: b :: l, _ => by
    have ⟨m, hm, hmin⟩ := list_min_Q f (b :: l) (fun h => by cases h)
    cases Q.le_total (f a) (f m) with
    | inl hle =>
      refine ⟨a, List.Mem.head _, fun x hx => ?_⟩
      cases hx with
      | head => exact Q.le_refl _
      | tail _ hx' => exact Q.le_trans hle (hmin x hx')
    | inr hle =>
      refine ⟨m, List.Mem.tail _ hm, fun x hx => ?_⟩
      cases hx with
      | head => exact hle
      | tail _ hx' => exact hmin x hx'

private def Feasible {m : Nat} (cons : List (Vec m × Q)) (x : Vec m) : Prop :=
  ∀ p ∈ cons, dot p.1 x ≤ p.2

private def IsTightRow {m : Nat} (cons : List (Vec m × Q)) (x : Vec m) (a : Vec m) : Prop :=
  ∃ b : Q, (a, b) ∈ cons ∧ dot a x = b

private theorem exists_vertex_aux {m : Nat} (cons : List (Vec m × Q))
    (hbox : ∀ j : Fin m, (stdBasis j, (1 : Q)) ∈ cons ∧ (negVec (stdBasis j), (0 : Q)) ∈ cons) :
    ∀ (k : Nat) (x : Vec m) (B : List (Vec m)),
      m - B.length = k →
      Feasible cons x →
      LinIndep B →
      (∀ a ∈ B, IsTightRow cons x a) →
      ∃ (x' : Vec m) (B' : List (Vec m)),
        Feasible cons x' ∧ LinIndep B' ∧ B'.length = m ∧ ∀ a ∈ B', IsTightRow cons x' a := by
  intro k
  induction k with
  | zero =>
    intro x B hk hx hlin htight
    have hle := linIndep_length_le B hlin
    exact ⟨x, B, hx, hlin, by omega, htight⟩
  | succ k ih =>
    intro x B hk hx hlin htight
    have hlt : B.length < m := by
      have hle := linIndep_length_le B hlin
      omega
    have ⟨d, ⟨j0, hj0ne⟩, hd_orth⟩ := exists_nonzero_orth B hlt
    cases Classical.em (∃ p ∈ cons, dot p.1 x = p.2 ∧ dot p.1 d ≠ 0) with
    | inl hex =>
      rcases hex with ⟨⟨a, b⟩, hmem, htx, htd⟩
      have hnot_sp : ¬ InSpan B a := fun hsp => htd (inSpan_orth_zero hd_orth hsp)
      have hlin' : LinIndep (a :: B) := LinIndep.cons hnot_sp hlin
      have htight' : ∀ r ∈ a :: B, IsTightRow cons x r := by
        intro r hr
        cases hr with
        | head => exact ⟨b, hmem, htx⟩
        | tail _ hr' => exact htight r hr'
      exact ih x (a :: B) (by simp; omega) hx hlin' htight'
    | inr hno_tight_d =>
      -- Orient `d` so `d' j0 > 0`
      have hd'_ex : ∃ d' : Vec m, (0 : Q) < d' j0 ∧
          (∀ a ∈ B, dot a d' = 0) ∧
          (∀ p ∈ cons, dot p.1 x = p.2 → dot p.1 d' = 0) := by
        cases Q.le_total (0 : Q) (d j0) with
        | inl hge =>
          have hpos : (0 : Q) < d j0 :=
            Q.lt_iff_le_not_le.mpr ⟨hge, fun hle => hj0ne (Q.le_antisymm hle hge)⟩
          refine ⟨d, hpos, hd_orth, ?_⟩
          intro p hp hpx
          cases Classical.em (dot p.1 d = 0) with
          | inl h0 => exact h0
          | inr hne => exact absurd ⟨p, hp, hpx, hne⟩ hno_tight_d
        | inr hle =>
          have hneg : d j0 < 0 :=
            Q.lt_iff_le_not_le.mpr ⟨hle, fun hge => hj0ne (Q.le_antisymm hle hge)⟩
          refine ⟨negVec d, q_neg_pos_of_neg hneg, ?_, ?_⟩
          · intro a ha; rw [dot_neg_right, hd_orth a ha, Q.neg_zero]
          · intro p hp hpx
            rw [dot_neg_right]
            cases Classical.em (dot p.1 d = 0) with
            | inl h0 => rw [h0, Q.neg_zero]
            | inr hne => exact absurd ⟨p, hp, hpx, hne⟩ hno_tight_d
      have ⟨d', hd'pos, hd'_orth, hd'_tight⟩ := hd'_ex
      let posCons : List (Vec m × Q) := cons.filter (fun p => decide ((0 : Q) < dot p.1 d'))
      have hpos_ne : posCons ≠ [] := by
        intro hemp
        have hmem_box : (stdBasis j0, (1 : Q)) ∈ posCons := by
          apply List.mem_filter.mpr
          refine ⟨(hbox j0).1, ?_⟩
          dsimp only
          rw [dot_stdBasis_left]
          exact decide_eq_true hd'pos
        rw [hemp] at hmem_box
        cases hmem_box
      let stepLen : Vec m × Q → Q := fun p => (p.2 - dot p.1 x) / dot p.1 d'
      have ⟨pStar, hpStar_mem, hpStar_min⟩ := list_min_Q stepLen posCons hpos_ne
      have ⟨hpStar_cons, hpStar_posB⟩ := List.mem_filter.mp hpStar_mem
      have hpStar_pos : (0 : Q) < dot pStar.1 d' := of_decide_eq_true hpStar_posB
      let t : Q := stepLen pStar
      have ht_pos : (0 : Q) < t := by
        have hle : dot pStar.1 x ≤ pStar.2 := hx pStar hpStar_cons
        have hne : dot pStar.1 x ≠ pStar.2 := fun heq =>
          Q.ne_of_lt hpStar_pos (hd'_tight pStar hpStar_cons heq).symm
        have hlt_x : dot pStar.1 x < pStar.2 :=
          Q.lt_iff_le_not_le.mpr ⟨hle, fun hge => hne (Q.le_antisymm hle hge)⟩
        exact Q.div_pos (Q.sub_pos.mpr hlt_x) hpStar_pos
      have ht_nonneg : (0 : Q) ≤ t := Q.le_of_lt ht_pos
      let x' : Vec m := fun j => x j + t * d' j
      have hdot_x' : ∀ a : Vec m, dot a x' = dot a x + t * dot a d' := by
        intro a
        show dot a (fun j => x j + t * d' j) = dot a x + t * dot a d'
        rw [dot_add_right, dot_smul_right]
      have hx'_feas : Feasible cons x' := by
        intro p hp
        rw [hdot_x']
        cases Q.le_total (dot p.1 d') (0 : Q) with
        | inl hnonpos =>
          have hmul : t * dot p.1 d' ≤ 0 := q_mul_nonpos_of_nonneg_of_nonpos ht_nonneg hnonpos
          have hadd := Q.add_le_add (hx p hp) hmul
          rw [Q.add_zero] at hadd
          exact hadd
        | inr hnonneg =>
          cases Classical.em (dot p.1 d' = 0) with
          | inl h0 =>
            rw [h0, Q.mul_zero, Q.add_zero]
            exact hx p hp
          | inr hne =>
            have hpos : (0 : Q) < dot p.1 d' :=
              Q.lt_iff_le_not_le.mpr ⟨hnonneg, fun hle => hne (Q.le_antisymm hle hnonneg)⟩
            have hp_mem : p ∈ posCons :=
              List.mem_filter.mpr ⟨hp, decide_eq_true hpos⟩
            have ht_le : t ≤ (p.2 - dot p.1 x) / dot p.1 d' := hpStar_min p hp_mem
            have hmul : t * dot p.1 d' ≤ p.2 - dot p.1 x := (Q.le_div_iff hpos).mp ht_le
            have hadd := Q.add_le_add_left hmul (dot p.1 x)
            rw [Q.add_comm (dot p.1 x) (p.2 - dot p.1 x), q_sub_add_cancel] at hadd
            exact hadd
      have hpStar_tight : dot pStar.1 x' = pStar.2 := by
        rw [hdot_x']
        have hne : dot pStar.1 d' ≠ 0 := (Q.ne_of_lt hpStar_pos).symm
        show dot pStar.1 x + ((pStar.2 - dot pStar.1 x) / dot pStar.1 d') * dot pStar.1 d' = pStar.2
        rw [Q.mul_div_cancel hne, Q.add_comm, q_sub_add_cancel]
      have hnot_sp : ¬ InSpan B pStar.1 := fun hsp =>
        Q.ne_of_lt hpStar_pos (inSpan_orth_zero hd'_orth hsp).symm
      have hlin' : LinIndep (pStar.1 :: B) := LinIndep.cons hnot_sp hlin
      have htight' : ∀ r ∈ pStar.1 :: B, IsTightRow cons x' r := by
        intro r hr
        cases hr with
        | head => exact ⟨pStar.2, hpStar_cons, hpStar_tight⟩
        | tail _ hr' =>
          have ⟨b, hb_cons, hbx⟩ := htight r hr'
          refine ⟨b, hb_cons, ?_⟩
          rw [hdot_x', hbx, hd'_orth r hr', Q.mul_zero, Q.add_zero]
      exact ih x' (pStar.1 :: B) (by simp; omega) hx'_feas hlin' htight'

private theorem exists_vertex {m : Nat} (cons : List (Vec m × Q))
    (hbox : ∀ j : Fin m, (stdBasis j, (1 : Q)) ∈ cons ∧ (negVec (stdBasis j), (0 : Q)) ∈ cons)
    {y : Vec m} (hy : Feasible cons y) :
    ∃ (x : Vec m) (B : List (Vec m)),
      Feasible cons x ∧ LinIndep B ∧ B.length = m ∧ ∀ a ∈ B, IsTightRow cons x a :=
  exists_vertex_aux cons hbox m y [] (by simp) hy LinIndep.nil (fun _ h => by cases h)

/-! ## 4. `LoopMasked` Projection and Minimal-Incomparability Chain Uncrossing -/

private def LoopMasked {m : Nat} (M : Matroid m) (E_act : Fin m → Bool) : Prop :=
  ∀ I : Fin m → Bool, M.Indep I → setSub I E_act

private theorem rank_inter_eq_of_loopMasked {m : Nat} {M : Matroid m} {E_act : Fin m → Bool}
    (hmask : LoopMasked M E_act) (A : Fin m → Bool) :
    M.rank (setInter A E_act) = M.rank A := by
  apply Nat.le_antisymm
  · exact M.rank_mono (fun e he => ((Bool.and_eq_true _ _).mp he).1)
  · have ⟨I, hIA, hIind, hIcard⟩ := M.exists_indep_subset_eq_rank A
    have hIE : setSub I E_act := hmask I hIind
    have hsub : setSub I (setInter A E_act) := fun e he => by
      unfold setInter; rw [hIA e he, hIE e he]; rfl
    have hIr : M.rank I = setCard I := (M.rank_eq_card_iff_indep I).mpr hIind
    have hle : M.rank I ≤ M.rank (setInter A E_act) := M.rank_mono hsub
    omega

private theorem sumSubsetQ_inter_eq_of_zero_outside {m : Nat} {x : Fin m → Q}
    {E_act : Fin m → Bool} (hzero : ∀ e, E_act e = false → x e = 0) (A : Fin m → Bool) :
    sumSubsetQ x (setInter A E_act) = sumSubsetQ x A := by
  unfold sumSubsetQ setInter
  apply sumFinQ_congr
  intro e
  cases hE : E_act e
  · cases A e <;> simp [hzero e hE]
  · cases A e <;> rfl

/-- Computable subset test on `Fin m → Bool`. -/
private def setSubB {m : Nat} (A B : Fin m → Bool) : Bool :=
  (List.finRange m).all (fun e => !A e || B e)

private theorem listAll_eq_true {α : Type u} (p : α → Bool) :
    ∀ (l : List α), l.all p = true ↔ ∀ a ∈ l, p a = true
  | [] => by simp
  | a :: l => by
    have ih := listAll_eq_true p l
    simp only [List.all_cons, Bool.and_eq_true, ih]
    constructor
    · intro ⟨ha, hl⟩ x hx
      cases hx with
      | head => exact ha
      | tail _ hx' => exact hl x hx'
    · intro h
      exact ⟨h a (List.Mem.head _), fun x hx => h x (List.Mem.tail _ hx)⟩

private theorem setSubB_eq_true {m : Nat} (A B : Fin m → Bool) :
    setSubB A B = true ↔ setSub A B := by
  unfold setSubB setSub
  rw [listAll_eq_true]
  constructor
  · intro h e hAe
    have h1 := h e (mem_finRange e)
    rw [hAe] at h1
    cases hBe : B e
    · rw [hBe] at h1; cases h1
    · rfl
  · intro h e _
    cases hAe : A e
    · rfl
    · rw [h e hAe]; rfl

private def IsStrictSub {m : Nat} (A B : Fin m → Bool) : Prop :=
  setSub A B ∧ ∃ e : Fin m, B e = true ∧ A e = false

private theorem isStrictSub_trans_left {m : Nat} {A B C : Fin m → Bool}
    (h1 : setSub A B) (h2 : IsStrictSub B C) : IsStrictSub A C := by
  refine ⟨setSub_trans h1 h2.1, ?_⟩
  have ⟨e, hCe, hBe⟩ := h2.2
  refine ⟨e, hCe, ?_⟩
  cases hAe : A e
  · rfl
  · rw [h1 e hAe] at hBe; cases hBe

private theorem isStrictSub_trans_right {m : Nat} {A B C : Fin m → Bool}
    (h1 : IsStrictSub A B) (h2 : setSub B C) : IsStrictSub A C := by
  have ⟨e, hBe, hAe⟩ := h1.2
  exact ⟨setSub_trans h1.1 h2, e, h2 e hBe, hAe⟩

/-- Strict ascending chain of nonempty subsets of `E_act` satisfying `Tight`. -/
private def IsChain {m : Nat} (E_act : Fin m → Bool) (Tight : (Fin m → Bool) → Prop) :
    List (Fin m → Bool) → Prop
  | [] => True
  | [A] => NonemptySet A ∧ setSub A E_act ∧ Tight A
  | A :: B :: rest =>
      NonemptySet A ∧ setSub A E_act ∧ Tight A ∧ IsStrictSub A B ∧ IsChain E_act Tight (B :: rest)

private theorem isChain_mem_props {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} :
    ∀ {C : List (Fin m → Bool)}, IsChain E_act Tight C →
      ∀ A ∈ C, NonemptySet A ∧ setSub A E_act ∧ Tight A
  | [], _, _, h => by cases h
  | [X], h, A, hA => by
    cases hA with
    | head => exact h
    | tail _ h' => cases h'
  | X :: Y :: rest, ⟨hne, hsub, ht, _, hrest⟩, A, hA => by
    cases hA with
    | head => exact ⟨hne, hsub, ht⟩
    | tail _ hA' => exact isChain_mem_props hrest A hA'

private theorem isChain_head_strictSub {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} :
    ∀ {A : Fin m → Bool} {rest : List (Fin m → Bool)},
      IsChain E_act Tight (A :: rest) → ∀ B ∈ rest, IsStrictSub A B
  | _, [], _, _, h => absurd h (by simp)
  | A, Y :: rest, ⟨_, _, _, hAY, hrest⟩, B, hB => by
    cases hB with
    | head => exact hAY
    | tail _ hB' =>
      have hYB := isChain_head_strictSub hrest B hB'
      exact isStrictSub_trans_right hAY hYB.1

private theorem isChain_comparable {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} :
    ∀ {C : List (Fin m → Bool)}, IsChain E_act Tight C →
      ∀ A ∈ C, ∀ B ∈ C, setSub A B ∨ setSub B A
  | [], _, _, h, _, _ => absurd h (by simp)
  | X :: rest, hC, A, hA, B, hB => by
    cases hA with
    | head =>
      cases hB with
      | head => exact Or.inl (setSub_refl X)
      | tail _ hB' => exact Or.inl (isChain_head_strictSub hC B hB').1
    | tail _ hA' =>
      cases hB with
      | head => exact Or.inr (isChain_head_strictSub hC A hA').1
      | tail _ hB' =>
        cases rest with
        | nil => cases hA'
        | cons Y rest' =>
          exact isChain_comparable hC.2.2.2.2 A hA' B hB'

private theorem isChain_card_bound {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} :
    ∀ {C : List (Fin m → Bool)}, IsChain E_act Tight C →
      ∀ A, C = A :: C.tail → setCard A + C.length ≤ m + 1
  | [], _, _, h => by cases h
  | [X], _, A, h => by
    have hAX : A = X := by injection h with h1; exact h1.symm
    rw [hAX]
    have hle := setCard_le_n X
    simp; omega
  | X :: Y :: rest, ⟨_, _, _, hXY, hrest⟩, A, h => by
    have hAX : A = X := by injection h with h1; exact h1.symm
    rw [hAX]
    have hlt : setCard X < setCard Y := setCard_lt hXY.1 hXY.2
    have ih := isChain_card_bound hrest Y rfl
    simp only [List.length_cons] at ih ⊢
    omega

private theorem isChain_length_le {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} {C : List (Fin m → Bool)}
    (hC : IsChain E_act Tight C) : C.length ≤ m := by
  cases C with
  | nil => exact Nat.zero_le m
  | cons A rest =>
    have hne : NonemptySet A := (isChain_mem_props hC A (List.Mem.head _)).1
    have hpos : 0 < setCard A := (setCard_pos_iff A).mpr hne
    have hbd := isChain_card_bound hC A rfl
    omega

private def insertChain {m : Nat} (B : Fin m → Bool) :
    List (Fin m → Bool) → List (Fin m → Bool)
  | [] => [B]
  | A :: rest =>
      if setSubB B A then B :: A :: rest else A :: insertChain B rest

private theorem insertChain_length {m : Nat} (B : Fin m → Bool) :
    ∀ C : List (Fin m → Bool), (insertChain B C).length = C.length + 1
  | [] => rfl
  | A :: rest => by
    unfold insertChain
    split
    · rfl
    · simp [insertChain_length B rest]

private theorem isStrictSub_of_sub_ne {m : Nat} {A B : Fin m → Bool}
    (hsub : setSub A B) (hne : ¬ (∀ e, A e = B e)) : IsStrictSub A B := by
  refine ⟨hsub, ?_⟩
  cases Classical.em (∃ e : Fin m, B e = true ∧ A e = false) with
  | inl hex => exact hex
  | inr hno =>
    exfalso
    apply hne
    intro e
    cases hAe : A e
    · cases hBe : B e
      · rfl
      · exact absurd ⟨e, hBe, hAe⟩ hno
    · exact (hsub e hAe).symm

private theorem insertChain_isChain {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} {B : Fin m → Bool}
    (hBne : NonemptySet B) (hBsub : setSub B E_act) (hBt : Tight B) :
    ∀ {C : List (Fin m → Bool)}, IsChain E_act Tight C →
      (∀ A ∈ C, (setSub A B ∨ setSub B A) ∧ ¬ (∀ e, A e = B e)) →
      IsChain E_act Tight (insertChain B C)
  | [], _, _ => ⟨hBne, hBsub, hBt⟩
  | [A], hA, hcomp => by
    unfold insertChain
    have ⟨hAB, hne⟩ := hcomp A (List.Mem.head _)
    cases hba : setSubB B A
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotBA : ¬ setSub B A := fun h => by
        rw [(setSubB_eq_true B A).mpr h] at hba; cases hba
      have hsubAB : setSub A B := hAB.resolve_right hnotBA
      exact ⟨hA.1, hA.2.1, hA.2.2, isStrictSub_of_sub_ne hsubAB hne, ⟨hBne, hBsub, hBt⟩⟩
    · simp only [↓reduceIte]
      have hsubBA : setSub B A := (setSubB_eq_true B A).mp hba
      exact ⟨hBne, hBsub, hBt, isStrictSub_of_sub_ne hsubBA (fun h => hne (fun e => (h e).symm)), hA⟩
  | A :: A2 :: rest, ⟨hneA, hsubA, htA, hAA2, hrest⟩, hcomp => by
    unfold insertChain
    have ⟨hAB, hneAB⟩ := hcomp A (List.Mem.head _)
    cases hba : setSubB B A
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnotBA : ¬ setSub B A := fun h => by
        rw [(setSubB_eq_true B A).mpr h] at hba; cases hba
      have hsubAB : setSub A B := hAB.resolve_right hnotBA
      have hstrictAB : IsStrictSub A B := isStrictSub_of_sub_ne hsubAB hneAB
      have hih := insertChain_isChain hBne hBsub hBt hrest
        (fun X hX => hcomp X (List.Mem.tail _ hX))
      cases hba2 : setSubB B A2
      · simp only [insertChain, hba2, Bool.false_eq_true, ↓reduceIte] at hih ⊢
        exact ⟨hneA, hsubA, htA, hAA2, hih⟩
      · simp only [insertChain, hba2, ↓reduceIte] at hih ⊢
        exact ⟨hneA, hsubA, htA, hstrictAB, hih⟩
    · simp only [↓reduceIte]
      have hsubBA : setSub B A := (setSubB_eq_true B A).mp hba
      exact ⟨hBne, hBsub, hBt,
        isStrictSub_of_sub_ne hsubBA (fun h => hneAB (fun e => (h e).symm)),
        ⟨hneA, hsubA, htA, hAA2, hrest⟩⟩

private theorem exists_max_bounded {α : Type u} (P : α → Prop) (f : α → Nat) :
    ∀ B : Nat, (∃ a, P a) → (∀ a, P a → f a ≤ B) →
      ∃ a, P a ∧ ∀ b, P b → f b ≤ f a
  | 0, ⟨a0, ha0⟩, hB =>
      ⟨a0, ha0, fun b hb => by have := hB b hb; omega⟩
  | B + 1, h0, hB => by
      cases Classical.em (∃ a, P a ∧ f a = B + 1) with
      | inl hex =>
          rcases hex with ⟨a, ha, hfa⟩
          exact ⟨a, ha, fun b hb => by have := hB b hb; omega⟩
      | inr hno =>
          apply exists_max_bounded P f B h0
          intro a ha
          have hle := hB a ha
          have hne : f a ≠ B + 1 := fun heq => hno ⟨a, ha, heq⟩
          omega

private def isCompB {m : Nat} (A B : Fin m → Bool) : Bool :=
  setSubB A B || setSubB B A

private theorem isCompB_eq_true {m : Nat} (A B : Fin m → Bool) :
    isCompB A B = true ↔ setSub A B ∨ setSub B A := by
  unfold isCompB
  rw [Bool.or_eq_true, setSubB_eq_true, setSubB_eq_true]

private theorem chi_submod_identity {m : Nat} (A B : Fin m → Bool) (e : Fin m) :
    chi B e = chi (setInter B A) e + chi (setUnion B A) e - chi A e := by
  unfold chi setInter setUnion
  cases B e <;> cases A e <;> simp [Q.add_zero, Q.zero_add, Q.sub_eq_add_neg, Q.neg_zero, Q.add_neg_cancel, Q.add_assoc]

private theorem countP_le_of_imp_mem {α : Type u} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → l.countP p ≤ l.countP q
  | [], _ => Nat.le_refl 0
  | a :: l, himp => by
    have ih := countP_le_of_imp_mem (l := l) (fun x hx => himp x (List.Mem.tail _ hx))
    rw [countP_cons_b2n, countP_cons_b2n]
    unfold b2n
    cases hp : p a
    · cases q a <;> simp <;> omega
    · rw [himp a (List.Mem.head _) hp]; simp; omega

private theorem countP_lt_of_imp_mem {α : Type u} {p q : α → Bool} :
    ∀ {l : List α},
      (∀ a ∈ l, p a = true → q a = true) →
      (∃ a ∈ l, q a = true ∧ p a = false) →
      l.countP p < l.countP q
  | [], _, ⟨_, h, _, _⟩ => absurd h (by simp)
  | a :: l, himp, ⟨b, hb, hqb, hpb⟩ => by
    rw [countP_cons_b2n, countP_cons_b2n]
    cases hb with
    | head =>
      have hle := countP_le_of_imp_mem (l := l) (fun x hx => himp x (List.Mem.tail _ hx))
      rw [hpb, hqb]
      unfold b2n; simp; omega
    | tail _ hb' =>
      have ih := countP_lt_of_imp_mem (l := l)
        (fun x hx => himp x (List.Mem.tail _ hx)) ⟨b, hb', hqb, hpb⟩
      unfold b2n
      cases hp : p a
      · cases q a <;> simp <;> omega
      · rw [himp a (List.Mem.head _) hp]; simp; omega

/-- Minimal-incomparability chain uncrossing for `∩, ∪`-closed tight subsets of `E_act`. -/
private theorem matroid_chain_uncrossing {m : Nat} {M : Matroid m} {x : Fin m → Q}
    {E_act : Fin m → Bool} (hx : InIndepPolytope M x) :
    let Tight : (Fin m → Bool) → Prop := fun A => sumSubsetQ x A = Q.ofNat (M.rank A)
    ∃ C : List (Fin m → Bool),
      IsChain E_act Tight C ∧
      ∀ B : Fin m → Bool, setSub B E_act → Tight B → InSpan (C.map chi) (chi B) := by
  intro Tight
  have ⟨C, hC_chain, hC_max⟩ := exists_max_bounded
    (fun C : List (Fin m → Bool) => IsChain E_act Tight C)
    List.length m ⟨[], trivial⟩ (fun C hC => isChain_length_le hC)
  refine ⟨C, hC_chain, ?_⟩
  -- Prove by strong induction on `incompCount C B`
  have hind : ∀ k : Nat, ∀ B : Fin m → Bool,
      C.countP (fun A => !isCompB A B) = k →
      setSub B E_act → Tight B → InSpan (C.map chi) (chi B) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro B hk hBsub hBt
      cases Classical.em (NonemptySet B) with
      | inr hemp =>
        apply inSpan_congr (u := fun _ => 0)
        · intro e
          unfold chi
          cases hBe : B e
          · rfl
          · exact absurd ⟨e, hBe⟩ hemp
        · exact InSpan.zero _
      | inl hBne =>
        cases Classical.em (∃ A ∈ C, ∀ e, A e = B e) with
        | inl hex =>
          rcases hex with ⟨A, hAC, hAB⟩
          apply inSpan_congr (u := chi A)
          · intro e; unfold chi; rw [hAB e]
          · exact inSpan_mem (List.mem_map_of_mem hAC)
        | inr hnot_eq =>
          cases Nat.eq_zero_or_pos k with
          | inl hk0 =>
            exfalso
            have hcomp_all : ∀ A ∈ C, (setSub A B ∨ setSub B A) ∧ ¬ (∀ e, A e = B e) := by
              intro A hAC
              refine ⟨?_, fun heq => hnot_eq ⟨A, hAC, heq⟩⟩
              cases hcb : isCompB A B
              · have hpos : 0 < C.countP (fun X => !isCompB X B) :=
                  (countP_pos_iff _ C).mpr ⟨A, hAC, by simp [hcb]⟩
                omega
              · exact (isCompB_eq_true A B).mp hcb
            let C' := insertChain B C
            have hC'_chain : IsChain E_act Tight C' :=
              insertChain_isChain hBne hBsub hBt hC_chain hcomp_all
            have hle := hC_max C' hC'_chain
            rw [insertChain_length] at hle
            omega
          | inr hkpos =>
            have ⟨Aj, hAjC, hAj_incomp⟩ := (countP_pos_iff _ C).mp (hk ▸ hkpos)
            have ⟨_, hAj_sub, hAj_t⟩ := isChain_mem_props hC_chain Aj hAjC
            have ⟨ht_inter, ht_union⟩ := tight_inter_union hx hBt hAj_t
            have hsub_inter : setSub (setInter B Aj) E_act :=
              fun e he => hBsub e ((Bool.and_eq_true _ _).mp he).1
            have hsub_union : setSub (setUnion B Aj) E_act := fun e he => by
              cases (Bool.or_eq_true _ _).mp he with
              | inl h => exact hBsub e h
              | inr h => exact hAj_sub e h
            have hlt_inter : C.countP (fun A => !isCompB A (setInter B Aj)) < k := by
              rw [← hk]
              apply countP_lt_of_imp_mem
              · intro A hAC hnot_c
                cases hcb : isCompB A B
                · rfl
                · exfalso
                  have hAB : setSub A B ∨ setSub B A := (isCompB_eq_true A B).mp hcb
                  have hcomp_inter : setSub A (setInter B Aj) ∨ setSub (setInter B Aj) A := by
                    cases isChain_comparable hC_chain A hAC Aj hAjC with
                    | inr hAjA =>
                      exact Or.inr (fun e he => hAjA e ((Bool.and_eq_true _ _).mp he).2)
                    | inl hAAj =>
                      cases hAB with
                      | inl hAsB =>
                        exact Or.inl (fun e he => by
                          unfold setInter; rw [hAsB e he, hAAj e he]; rfl)
                      | inr hBsA =>
                        exact Or.inr (fun e he => hBsA e ((Bool.and_eq_true _ _).mp he).1)
                  have hc : isCompB A (setInter B Aj) = true :=
                    (isCompB_eq_true A (setInter B Aj)).mpr hcomp_inter
                  rw [hc] at hnot_c; cases hnot_c
              · refine ⟨Aj, hAjC, hAj_incomp, ?_⟩
                have hc : isCompB Aj (setInter B Aj) = true :=
                  (isCompB_eq_true Aj (setInter B Aj)).mpr
                    (Or.inr (fun e he => ((Bool.and_eq_true _ _).mp he).2))
                simp [hc]
            have hlt_union : C.countP (fun A => !isCompB A (setUnion B Aj)) < k := by
              rw [← hk]
              apply countP_lt_of_imp_mem
              · intro A hAC hnot_c
                cases hcb : isCompB A B
                · rfl
                · exfalso
                  have hAB : setSub A B ∨ setSub B A := (isCompB_eq_true A B).mp hcb
                  have hcomp_union : setSub A (setUnion B Aj) ∨ setSub (setUnion B Aj) A := by
                    cases isChain_comparable hC_chain A hAC Aj hAjC with
                    | inl hAAj =>
                      exact Or.inl (fun e he => by
                        unfold setUnion; rw [hAAj e he]; simp)
                    | inr hAjA =>
                      cases hAB with
                      | inl hAsB =>
                        exact Or.inl (fun e he => by
                          unfold setUnion; rw [hAsB e he]; rfl)
                      | inr hBsA =>
                        exact Or.inr (fun e he => by
                          cases (Bool.or_eq_true _ _).mp he with
                          | inl h => exact hBsA e h
                          | inr h => exact hAjA e h)
                  have hc : isCompB A (setUnion B Aj) = true :=
                    (isCompB_eq_true A (setUnion B Aj)).mpr hcomp_union
                  rw [hc] at hnot_c; cases hnot_c
              · refine ⟨Aj, hAjC, hAj_incomp, ?_⟩
                have hc : isCompB Aj (setUnion B Aj) = true :=
                  (isCompB_eq_true Aj (setUnion B Aj)).mpr
                    (Or.inl (fun e he => by unfold setUnion; rw [he]; simp))
                simp [hc]
            have hsp_inter : InSpan (C.map chi) (chi (setInter B Aj)) :=
              ih _ hlt_inter (setInter B Aj) rfl hsub_inter ht_inter
            have hsp_union : InSpan (C.map chi) (chi (setUnion B Aj)) :=
              ih _ hlt_union (setUnion B Aj) rfl hsub_union ht_union
            have hsp_Aj : InSpan (C.map chi) (chi Aj) :=
              inSpan_mem (List.mem_map_of_mem hAjC)
            apply inSpan_congr
              (u := fun e => (chi (setInter B Aj) e + chi (setUnion B Aj) e) - chi Aj e)
            · intro e; exact (chi_submod_identity Aj B e).symm
            · exact inSpan_sub (inSpan_add hsp_inter hsp_union) hsp_Aj
  exact fun B hBsub hBt => hind _ B rfl hBsub hBt


/-! ## 5. Unified 6-Token Charging and `weighted_kls_rounding` (Lemma 3.2) -/

private def chainTop {m : Nat} : List (Fin m → Bool) → Fin m → Bool
  | [] => setEmpty
  | [A] => A
  | _ :: B :: rest => chainTop (B :: rest)

private theorem chainTop_sub {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} :
    ∀ {C : List (Fin m → Bool)}, IsChain E_act Tight C → setSub (chainTop C) E_act
  | [], _ => fun _ h => by cases h
  | [A], h => h.2.1
  | _ :: B :: rest, h => chainTop_sub (C := B :: rest) h.2.2.2.2

private theorem chainTop_mem_of_ne_nil {m : Nat} :
    ∀ {C : List (Fin m → Bool)}, C ≠ [] → chainTop C ∈ C
  | [], h => absurd rfl h
  | [_], _ => List.Mem.head _
  | _ :: B :: rest, _ => List.Mem.tail _ (chainTop_mem_of_ne_nil (C := B :: rest) (fun h => by cases h))

private theorem sumSubsetQ_pos_of_nonempty {m : Nat} {x : Fin m → Q} {E_act A : Fin m → Bool}
    (hxpos : ∀ e : Fin m, E_act e = true → (0 : Q) < x e)
    (hsub : setSub A E_act) (hne : NonemptySet A) :
    (0 : Q) < sumSubsetQ x A := by
  have ⟨e0, hAe0⟩ := hne
  unfold sumSubsetQ
  rw [sumFinQ_eq_listSumQ]
  have hlt : listSumQ (List.finRange m) (fun _ => 0) <
      listSumQ (List.finRange m) (fun e => if A e then x e else 0) := by
    apply listSumQ_lt_of_le_of_exists_lt
    · intro e _
      cases hAe : A e
      · exact Q.le_refl 0
      · exact Q.le_of_lt (hxpos e (hsub e hAe))
    · refine ⟨e0, mem_finRange e0, ?_⟩
      rw [hAe0]
      exact hxpos e0 (hsub e0 hAe0)
  rw [listSumQ_zero] at hlt
  exact hlt

private theorem chain_rank_bound {m : Nat} {M : Matroid m} {x : Fin m → Q} {E_act : Fin m → Bool}
    (hxpos : ∀ e : Fin m, E_act e = true → (0 : Q) < x e) :
    ∀ {C : List (Fin m → Bool)},
      IsChain E_act (fun A => sumSubsetQ x A = Q.ofNat (M.rank A)) C →
      ∀ A, C = A :: C.tail → M.rank A + C.length ≤ M.rank (chainTop C) + 1
  | [], _, _, h => by cases h
  | [X], _, A, h => by
    have hAX : A = X := by injection h with h1; exact h1.symm
    rw [hAX]; simp [chainTop]
  | X :: Y :: rest, ⟨_, hXsub, hXt, hXY, hrest⟩, A, h => by
    have hAX : A = X := by injection h with h1; exact h1.symm
    rw [hAX]
    have ⟨_, hYsub, hYt⟩ := isChain_mem_props hrest Y (List.Mem.head _)
    have hdiff_sub : setSub (setDiff Y X) E_act :=
      fun e he => hYsub e ((Bool.and_eq_true _ _).mp he).1
    have hdiff_ne : NonemptySet (setDiff Y X) := by
      have ⟨e, hYe, hXe⟩ := hXY.2
      exact ⟨e, by unfold setDiff; rw [hYe, hXe]; rfl⟩
    have hdiff_pos : (0 : Q) < sumSubsetQ x (setDiff Y X) :=
      sumSubsetQ_pos_of_nonempty hxpos hdiff_sub hdiff_ne
    have hinter_eq : sumSubsetQ x (setInter Y X) = sumSubsetQ x X := by
      apply sumSubsetQ_congr_set
      intro e
      unfold setInter
      cases hXe : X e
      · simp
      · rw [hXY.1 e hXe]; rfl
    have hsumY : sumSubsetQ x Y = sumSubsetQ x X + sumSubsetQ x (setDiff Y X) := by
      rw [sumSubsetQ_add_diff x Y X, hinter_eq]
    have hltQ : Q.ofNat (M.rank X) < Q.ofNat (M.rank Y) := by
      rw [← hXt, ← hYt, hsumY]
      have h1 := Q.add_lt_add_left hdiff_pos (sumSubsetQ x X)
      rw [Q.add_zero] at h1
      exact h1
    have hltN : M.rank X < M.rank Y := Q.ofNat_lt_ofNat.mp hltQ
    have ih := chain_rank_bound hxpos hrest Y rfl
    simp only [chainTop, List.length_cons] at ih ⊢
    omega

private theorem chain_length_le_rank_top {m : Nat} {M : Matroid m} {x : Fin m → Q}
    {E_act : Fin m → Bool} (hxpos : ∀ e : Fin m, E_act e = true → (0 : Q) < x e)
    {C : List (Fin m → Bool)}
    (hC : IsChain E_act (fun A => sumSubsetQ x A = Q.ofNat (M.rank A)) C) :
    C.length ≤ M.rank (chainTop C) := by
  cases C with
  | nil => exact Nat.zero_le _
  | cons A rest =>
    have ⟨hAne, hAsub, hAt⟩ := isChain_mem_props hC A (List.Mem.head _)
    have hposQ : (0 : Q) < Q.ofNat (M.rank A) := by
      rw [← hAt]
      exact sumSubsetQ_pos_of_nonempty hxpos hAsub hAne
    have hposN : 0 < M.rank A := Q.ofNat_lt_ofNat.mp (by rw [Q.ofNat_zero]; exact hposQ)
    have hbd := chain_rank_bound hxpos hC A rfl
    omega

private theorem linIndep_stdBasis_list {m : Nat} :
    ∀ {l : List (Fin m)}, NoDup l → LinIndep (l.map stdBasis)
  | [], _ => LinIndep.nil
  | a :: rest, .cons hnot hnd => by
    rw [List.map_cons]
    refine LinIndep.cons ?_ (linIndep_stdBasis_list hnd)
    intro hsp
    have hzero : stdBasis a a = 0 := by
      apply inSpan_zero_at a _ hsp
      intro b hb
      have ⟨e, he, hbe⟩ := List.mem_map.mp hb
      rw [← hbe]
      unfold stdBasis
      have hne : (a == e) = false := by
        cases hae : (a == e)
        · rfl
        · exact absurd (beq_iff_eq.mp hae ▸ he) hnot
      rw [hne]; rfl
    unfold stdBasis at hzero
    simp only [beq_self_eq_true, ↓reduceIte] at hzero
    exact Q.one_ne_zero hzero

private theorem linIndep_chain_above {m : Nat} {E_act : Fin m → Bool}
    {Tight : (Fin m → Bool) → Prop} :
    ∀ (C : List (Fin m → Bool)) (A_prev : Fin m → Bool) (base : List (Vec m)),
      LinIndep base →
      (∀ b ∈ base, ∀ e : Fin m, E_act e = true → A_prev e = false → b e = 0) →
      IsChain E_act Tight C →
      (∀ A ∈ C, IsStrictSub A_prev A) →
      LinIndep (C.reverse.map chi ++ base)
  | [], _, base, hbase, _, _, _ => hbase
  | A :: rest, A_prev, base, hbase, hzero, hC, habove => by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append]
    have ⟨_, hAsub, _⟩ := isChain_mem_props hC A (List.Mem.head _)
    have hstrictA : IsStrictSub A_prev A := habove A (List.Mem.head _)
    have hlin_A : LinIndep (chi A :: base) := by
      refine LinIndep.cons ?_ hbase
      intro hsp
      have ⟨e0, hAe0, hAp0⟩ := hstrictA.2
      have hzero_A : chi A e0 = 0 :=
        inSpan_zero_at e0 (fun b hb => hzero b hb e0 (hAsub e0 hAe0) hAp0) hsp
      unfold chi at hzero_A
      rw [hAe0] at hzero_A
      exact Q.one_ne_zero hzero_A
    have hzero_A : ∀ b ∈ chi A :: base, ∀ e : Fin m, E_act e = true → A e = false → b e = 0 := by
      intro b hb e hEe hAe
      cases hb with
      | head => unfold chi; rw [hAe]; rfl
      | tail _ hb' =>
        have hAp_e : A_prev e = false := by
          cases h : A_prev e
          · rfl
          · rw [hstrictA.1 e h] at hAe; cases hAe
        exact hzero b hb' e hEe hAp_e
    have hC_rest : IsChain E_act Tight rest := by
      cases rest with
      | nil => trivial
      | cons _ _ => exact hC.2.2.2.2
    exact linIndep_chain_above rest A (chi A :: base) hlin_A hzero_A hC_rest
      (fun B hB => isChain_head_strictSub hC B hB)

private theorem inSpan_vec_of_support_list {m : Nat} {B : List (Vec m)} {u : Vec m} :
    ∀ (l : List (Fin m)), NoDup l →
      (∀ j ∈ l, u j ≠ 0 → stdBasis j ∈ B) →
      InSpan B (fun i => if l.any (fun j => j == i) then u i else 0)
  | [], _, _ => InSpan.zero B
  | a :: rest, .cons hnot hnd, hsupp => by
    have ih := inSpan_vec_of_support_list rest hnd (fun j hj => hsupp j (List.Mem.tail _ hj))
    have hpoint : ∀ i : Fin m,
        (if (a :: rest).any (fun j => j == i) then u i else 0) =
        u a * stdBasis a i + (if rest.any (fun j => j == i) then u i else 0) := by
      intro i
      rw [List.any_cons]
      cases hai : (a == i)
      · unfold stdBasis
        have hia : (i == a) = false := by
          cases h : (i == a)
          · rfl
          · rw [beq_iff_eq.mp h, beq_self_eq_true] at hai; cases hai
        simp only [Bool.false_or, hia, Bool.false_eq_true, ↓reduceIte, Q.mul_zero, Q.zero_add]
      · have heq : a = i := beq_iff_eq.mp hai
        subst heq
        have hrest_false : rest.any (fun j => j == a) = false := by
          cases hr : rest.any (fun j => j == a)
          · rfl
          · have ⟨x, hx, hxa⟩ := List.any_eq_true.mp hr
            exact absurd (beq_iff_eq.mp hxa ▸ hx) hnot
        unfold stdBasis
        simp only [hrest_false, Bool.true_or, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Q.mul_one, Q.add_zero]
    cases Classical.em (u a = 0) with
    | inl hua0 =>
      apply inSpan_congr (u := fun i => if rest.any (fun j => j == i) then u i else 0) _ ih
      intro i
      rw [hpoint i, hua0, Q.zero_mul, Q.zero_add]
    | inr huane =>
      apply inSpan_congr
        (u := fun i => u a * stdBasis a i + (if rest.any (fun j => j == i) then u i else 0))
      · intro i; exact (hpoint i).symm
      · exact InSpan.add_smul (u a) (hsupp a (List.Mem.head _) huane) ih

private theorem inSpan_vec_of_support {m : Nat} {B : List (Vec m)} {u : Vec m}
    (hsupp : ∀ j : Fin m, u j ≠ 0 → stdBasis j ∈ B) : InSpan B u := by
  have h := inSpan_vec_of_support_list (List.finRange m) (noDup_finRange m) (fun j _ => hsupp j)
  apply inSpan_congr _ h
  intro i
  have hany : (List.finRange m).any (fun j => j == i) = true :=
    List.any_eq_true.mpr ⟨i, mem_finRange i, beq_self_eq_true i⟩
  rw [hany]; rfl

private theorem inSpan_listSumQ {m : Nat} {α : Type u} (row : α → Vec m) :
    ∀ l : List α, InSpan (l.map row) (fun e => listSumQ l (fun v => row v e))
  | [] => InSpan.zero []
  | v :: rest => by
    rw [List.map_cons]
    have ih := inSpan_listSumQ row rest
    apply inSpan_congr (u := fun e => (1 : Q) * row v e + listSumQ rest (fun w => row w e))
    · intro e; rw [Q.one_mul, listSumQ_cons]
    · exact InSpan.add_smul 1 (List.Mem.head _)
        (inSpan_mono (fun x hx => List.Mem.tail _ hx) ih)

/-- Core fixed-`Fin m` iterative rounding loop by strong induction on `setCard E_act + setCard W_act`. -/
private theorem weighted_kls_rounding_loop
    {m n : Nat}
    (W : Fin m → Fin n → Nat)
    (evenV : Fin n → Bool)
    (hW_sum : ∀ e : Fin m, sumFin n (fun v => W e v) ≤ 6) :
    ∀ (meas : Nat) (M : Matroid m) (E_act : Fin m → Bool) (W_act : Fin n → Bool)
      (T : Fin n → Nat) (y : Fin m → Q),
      setCard E_act + setCard W_act = meas →
      LoopMasked M E_act →
      (∀ e : Fin m, E_act e = false → y e = 0) →
      (∀ v : Fin n, W_act v = true → evenV v = true →
        T v % 2 = 0 ∧ ∀ e : Fin m, W e v % 2 = 0) →
      InBasePolytope M y →
      (∀ v : Fin n, W_act v = true →
        sumFinQ m (fun e => Q.ofNat (W e v) * y e) ≤ Q.ofNat (T v)) →
      ∃ F : Fin m → Bool,
        M.IsBase F ∧
        ∀ v : Fin n, W_act v = true →
          sumSet F (fun e => W e v) ≤ T v + if evenV v then 4 else 5 := by
  intro meas
  induction meas using Nat.strongRecOn with
  | ind meas ih =>
    intro M E_act W_act T y hmeas hmask hy_zero hW_even hy_base hy_deg
    -- Base case 1: `W_act` is empty
    cases Nat.eq_zero_or_pos (setCard W_act) with
    | inl hW0 =>
      have ⟨F, hF⟩ := M.exists_base
      refine ⟨F, hF, fun v hv => ?_⟩
      have hpos : 0 < setCard W_act := (setCard_pos_iff W_act).mpr ⟨v, hv⟩
      omega
    | inr hWpos =>
      -- Base case 2: `E_act` is empty
      cases Nat.eq_zero_or_pos (setCard E_act) with
      | inl hE0 =>
        have ⟨F, hF⟩ := M.exists_base
        have hF_false : ∀ e : Fin m, F e = false := by
          intro e
          cases hFe : F e
          · rfl
          · have hEe : E_act e = true := hmask F hF.1 e hFe
            have hpos : 0 < setCard E_act := (setCard_pos_iff E_act).mpr ⟨e, hEe⟩
            omega
        refine ⟨F, hF, fun v _ => ?_⟩
        rw [sumSet_empty_eq_zero hF_false]
        exact Nat.zero_le _
      | inr hEpos =>
        -- Build active-masked degree row vectors and linear inequality system `cons`
        let rowW_act : Fin n → Vec m := fun v e => if E_act e then Q.ofNat (W e v) else 0
        have hdot_rowW : ∀ (v : Fin n) (z : Vec m),
            (∀ e, E_act e = false → z e = 0) →
            dot (rowW_act v) z = sumFinQ m (fun e => Q.ofNat (W e v) * z e) := by
          intro v z hz0
          unfold dot rowW_act
          apply sumFinQ_congr
          intro e
          cases hE : E_act e
          · simp [hz0 e hE, Q.mul_zero]
          · rfl
        let boxUp : List (Vec m × Q) := (List.finRange m).map (fun j => (stdBasis j, (1 : Q)))
        let boxLo : List (Vec m × Q) := (List.finRange m).map (fun j => (negVec (stdBasis j), (0 : Q)))
        let inactZero : List (Vec m × Q) :=
          ((List.finRange m).filter (fun j => !E_act j)).map (fun j => (stdBasis j, (0 : Q)))
        let rankCons : List (Vec m × Q) :=
          (allSubsets m).map (fun A => (chi A, Q.ofNat (M.rank A)))
        let baseLo : List (Vec m × Q) := [(negVec (chi setUniv), -Q.ofNat (M.rank setUniv))]
        let degCons : List (Vec m × Q) :=
          ((List.finRange n).filter W_act).map (fun v => (rowW_act v, Q.ofNat (T v)))
        let cons : List (Vec m × Q) :=
          boxUp ++ (boxLo ++ (inactZero ++ (rankCons ++ (baseLo ++ degCons))))
        have hbox : ∀ j : Fin m, (stdBasis j, (1 : Q)) ∈ cons ∧ (negVec (stdBasis j), (0 : Q)) ∈ cons := by
          intro j
          have h1 : (stdBasis j, (1 : Q)) ∈ boxUp := List.mem_map_of_mem (mem_finRange j)
          have h2 : (negVec (stdBasis j), (0 : Q)) ∈ boxLo := List.mem_map_of_mem (mem_finRange j)
          constructor
          · simp only [cons, List.mem_append]; exact Or.inl h1
          · simp only [cons, List.mem_append]; exact Or.inr (Or.inl h2)
        have hy_le_one : ∀ j : Fin m, y j ≤ (1 : Q) := by
          intro j
          let sing : Fin m → Bool := fun i => i == j
          have hsum_sing : sumSubsetQ y sing = y j := sumFinQ_single j y
          have hr_sing : M.rank sing ≤ 1 := by
            have h1 := M.rank_le_card sing
            have h2 : setCard sing = 1 := setCard_singleton j
            omega
          have hle1 : sumSubsetQ y sing ≤ Q.ofNat (M.rank sing) := hy_base.1.2 sing
          have hle2 : Q.ofNat (M.rank sing) ≤ Q.ofNat 1 := Q.ofNat_le_ofNat.mpr hr_sing
          rw [hsum_sing] at hle1
          rw [Q.ofNat_one] at hle2
          exact Q.le_trans hle1 hle2
        have hy_feas : Feasible cons y := by
          intro p hp
          simp only [cons, List.mem_append] at hp
          rcases hp with h | h | h | h | h | h
          · have ⟨j, _, hjp⟩ := List.mem_map.mp h
            rw [← hjp]; dsimp only; rw [dot_stdBasis_left]; exact hy_le_one j
          · have ⟨j, _, hjp⟩ := List.mem_map.mp h
            rw [← hjp]; dsimp only; rw [dot_neg_left, dot_stdBasis_left]
            have h1 := Q.neg_le_neg (hy_base.1.1 j)
            rw [Q.neg_zero] at h1; exact h1
          · have ⟨j, hj, hjp⟩ := List.mem_map.mp h
            have hjE : E_act j = false := by
              have hb := (List.mem_filter.mp hj).2
              cases hE : E_act j
              · rfl
              · rw [hE] at hb; cases hb
            rw [← hjp]; dsimp only; rw [dot_stdBasis_left, hy_zero j hjE]
            exact Q.le_refl 0
          · have ⟨A, _, hAp⟩ := List.mem_map.mp h
            rw [← hAp]; dsimp only; rw [dot_chi_left]; exact hy_base.1.2 A
          · simp only [baseLo, List.mem_singleton] at h
            rw [h]; dsimp only; rw [dot_neg_left, dot_chi_left, sumSubsetQ_univ, hy_base.2]
            exact Q.le_refl _
          · have ⟨v, hv, hvp⟩ := List.mem_map.mp h
            have hvW : W_act v = true := (List.mem_filter.mp hv).2
            rw [← hvp]; dsimp only; rw [hdot_rowW v y hy_zero]
            exact hy_deg v hvW
        -- Obtain an extreme point `(x, B)` of `cons`
        have ⟨x, B, hx_feas, hB_lin, hB_len, hB_tight⟩ := exists_vertex cons hbox hy_feas
        -- Extract matroid base polytope, inactive-zero, and degree feasibility for `x`
        have hx_nonneg : ∀ j : Fin m, (0 : Q) ≤ x j := by
          intro j
          have h := hx_feas _ (hbox j).2
          dsimp only at h
          rw [dot_neg_left, dot_stdBasis_left] at h
          have h1 := Q.neg_le_neg h
          rw [Q.neg_neg, Q.neg_zero] at h1
          exact h1
        have hx_le_one : ∀ j : Fin m, x j ≤ (1 : Q) := by
          intro j
          have h := hx_feas _ (hbox j).1
          dsimp only at h
          rw [dot_stdBasis_left] at h
          exact h
        have hx_zero : ∀ j : Fin m, E_act j = false → x j = 0 := by
          intro j hjE
          have hmem : (stdBasis j, (0 : Q)) ∈ cons := by
            have h1 : (stdBasis j, (0 : Q)) ∈ inactZero :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_finRange j, by simp [hjE]⟩)
            simp only [cons, List.mem_append]; exact Or.inr (Or.inr (Or.inl h1))
          have hle := hx_feas _ hmem
          dsimp only at hle
          rw [dot_stdBasis_left] at hle
          exact Q.le_antisymm hle (hx_nonneg j)
        have hx_rank : ∀ A : Fin m → Bool, sumSubsetQ x A ≤ Q.ofNat (M.rank A) := by
          intro A
          have hmem : (chi A, Q.ofNat (M.rank A)) ∈ cons := by
            have h1 : (chi A, Q.ofNat (M.rank A)) ∈ rankCons :=
              List.mem_map_of_mem (mem_allSubsets m A)
            simp only [cons, List.mem_append]; exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          have hle := hx_feas _ hmem
          dsimp only at hle
          rw [dot_chi_left] at hle
          exact hle
        have hx_base : InBasePolytope M x := by
          refine ⟨⟨hx_nonneg, hx_rank⟩, ?_⟩
          apply Q.le_antisymm
          · rw [← sumSubsetQ_univ]; exact hx_rank setUniv
          · have hmem : (negVec (chi setUniv), -Q.ofNat (M.rank setUniv)) ∈ cons := by
              simp only [cons, baseLo, List.mem_append, List.mem_singleton]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl trivial))))
            have hle := hx_feas _ hmem
            dsimp only at hle
            rw [dot_neg_left, dot_chi_left, sumSubsetQ_univ] at hle
            have h1 := Q.neg_le_neg hle
            rw [Q.neg_neg, Q.neg_neg] at h1
            exact h1
        have hx_deg : ∀ v : Fin n, W_act v = true →
            sumFinQ m (fun e => Q.ofNat (W e v) * x e) ≤ Q.ofNat (T v) := by
          intro v hvW
          have hmem : (rowW_act v, Q.ofNat (T v)) ∈ cons := by
            have h1 : (rowW_act v, Q.ofNat (T v)) ∈ degCons :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_finRange v, hvW⟩)
            simp only [cons, List.mem_append]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))
          have hle := hx_feas _ hmem
          dsimp only at hle
          rw [hdot_rowW v x hx_zero] at hle
          exact hle
        -- Branch 1: Some active edge has `x e = 0` or `x e = 1`
        cases Classical.em (∃ e : Fin m, E_act e = true ∧ (x e = 0 ∨ x e = 1)) with
        | inl hex =>
          rcases hex with ⟨e_int, hEe_int, hx_int⟩
          let E0 : Fin m → Bool := fun e => decide (x e = 0)
          let E1 : Fin m → Bool := fun e => decide (x e = 1)
          have ⟨hdisj, hE1, hrank, hx'_base⟩ := inBasePolytope_minor hx_base
          let M' : Matroid m := M.minor E0 E1 hdisj hE1
          let x' : Fin m → Q := fun e => if E0 e || E1 e then 0 else x e
          let E_act' : Fin m → Bool := fun e => E_act e && !(E0 e || E1 e)
          have hE_sub : setSub E_act' E_act :=
            fun e he => ((Bool.and_eq_true _ _).mp he).1
          have hE_lt : setCard E_act' < setCard E_act := by
            apply setCard_lt hE_sub
            refine ⟨e_int, hEe_int, ?_⟩
            unfold E_act'
            have hor : (E0 e_int || E1 e_int) = true := by
              cases hx_int with
              | inl h0 => simp [E0, h0]
              | inr h1 => simp [E1, h1]
            rw [hor]; simp
          have hmask' : LoopMasked M' E_act' := by
            intro I hI e hIe
            have hnot01 : E0 e = false ∧ E1 e = false := by
              constructor
              · cases h0 : E0 e
                · rfl
                · exact absurd hIe (by rw [M.minor_indep_disj E0 E1 hdisj hE1 hI e (Or.inl h0)]; simp)
              · cases h1 : E1 e
                · rfl
                · exact absurd hIe (by rw [M.minor_indep_disj E0 E1 hdisj hE1 hI e (Or.inr h1)]; simp)
            have hEe : E_act e = true := by
              cases hE : E_act e
              · have hx0 : x e = 0 := hx_zero e hE
                have h0 : E0 e = true := decide_eq_true hx0
                rw [h0] at hnot01; cases hnot01.1
              · rfl
            unfold E_act'
            rw [hEe, hnot01.1, hnot01.2]; rfl
          have hx'_zero : ∀ e : Fin m, E_act' e = false → x' e = 0 := by
            intro e hE'
            unfold x'
            cases hor : (E0 e || E1 e)
            · exfalso
              have hEe : E_act e = false := by
                unfold E_act' at hE'
                rw [hor] at hE'
                simpa using hE'
              have h0 : E0 e = true := decide_eq_true (hx_zero e hEe)
              rw [h0] at hor; simp at hor
            · rfl
          let s1 : Fin n → Nat := fun v => sumSet E1 (fun e => W e v)
          let T' : Fin n → Nat := fun v => T v - s1 v
          have hs1_le : ∀ v : Fin n, W_act v = true → s1 v ≤ T v := by
            intro v hvW
            apply Q.ofNat_le_ofNat.mp
            apply Q.le_trans _ (hx_deg v hvW)
            unfold s1 sumSet
            rw [← sumFinQ_ofNat]
            apply sumFinQ_le
            intro e
            cases h1 : E1 e
            · simp only [Bool.false_eq_true, ↓reduceIte, Q.ofNat_zero]
              exact Q.mul_nonneg (Q.ofNat_nonneg _) (hx_nonneg e)
            · have hxe1 : x e = 1 := of_decide_eq_true h1
              simp only [↓reduceIte, hxe1, Q.mul_one]
              exact Q.le_refl _
          have hx'_deg : ∀ v : Fin n, W_act v = true →
              sumFinQ m (fun e => Q.ofNat (W e v) * x' e) ≤ Q.ofNat (T' v) := by
            intro v hvW
            apply q_add_le_cancel_right (c := Q.ofNat (s1 v))
            have hTr : Q.ofNat (T' v) + Q.ofNat (s1 v) = Q.ofNat (T v) := by
              rw [← Q.ofNat_add]
              exact congrArg Q.ofNat (Nat.sub_add_cancel (hs1_le v hvW))
            rw [hTr]
            have hsum_eq :
                sumFinQ m (fun e => Q.ofNat (W e v) * x' e) + Q.ofNat (s1 v) =
                sumFinQ m (fun e => Q.ofNat (W e v) * x e) := by
              unfold s1 sumSet
              rw [← sumFinQ_ofNat, ← sumFinQ_add]
              apply sumFinQ_congr
              intro e
              unfold x'
              cases h0 : E0 e
              · cases h1 : E1 e
                · simp [Q.ofNat_zero, Q.add_zero]
                · have hxe1 : x e = 1 := of_decide_eq_true h1
                  simp [hxe1, Q.mul_zero, Q.zero_add, Q.mul_one]
              · have hxe0 : x e = 0 := of_decide_eq_true h0
                have h1 : E1 e = false := hdisj e h0
                simp [h1, hxe0, Q.ofNat_zero, Q.mul_zero, Q.add_zero]
            rw [hsum_eq]
            exact hx_deg v hvW
          have hW_even' : ∀ v : Fin n, W_act v = true → evenV v = true →
              T' v % 2 = 0 ∧ ∀ e : Fin m, W e v % 2 = 0 := by
            intro v hvW hev
            have ⟨hTev, hWev⟩ := hW_even v hvW hev
            refine ⟨?_, hWev⟩
            have hs1_ev : s1 v % 2 = 0 := by
              unfold s1 sumSet
              rw [sumFin_eq_listSumNat]
              apply listSumNat_even
              intro e _
              cases E1 e
              · rfl
              · exact hWev e
            have hle := hs1_le v hvW
            unfold T'; omega
          have hmeas' : setCard E_act' + setCard W_act < meas := by omega
          have ⟨F', hF'_base, hF'_deg⟩ :=
            ih _ hmeas' M' E_act' W_act T' x' rfl hmask' hx'_zero hW_even' hx'_base hx'_deg
          have hF_base : M.IsBase (setUnion F' E1) :=
            M.base_lift_minor E0 E1 hdisj hE1 hrank hF'_base
          have hF'_disj : ∀ e : Fin m, F' e = true → E1 e = false := by
            intro e hFe
            cases h1 : E1 e
            · rfl
            · exact absurd hFe (by rw [M.minor_indep_disj E0 E1 hdisj hE1 hF'_base.1 e (Or.inr h1)]; simp)
          refine ⟨setUnion F' E1, hF_base, fun v hvW => ?_⟩
          rw [sumSet_union_of_disj hF'_disj]
          have hbd := hF'_deg v hvW
          have hle := hs1_le v hvW
          change sumSet F' (fun e => W e v) + s1 v ≤ T v + if evenV v then 4 else 5
          change sumSet F' (fun e => W e v) ≤ T v - s1 v + if evenV v then 4 else 5 at hbd
          omega
        -- Branch 2: Every active edge satisfies `0 < x e < 1`
        | inr hstrict_frac =>
          have hx_pos : ∀ e : Fin m, E_act e = true → (0 : Q) < x e := by
            intro e hEe
            have hne : x e ≠ 0 := fun h0 => hstrict_frac ⟨e, hEe, Or.inl h0⟩
            exact Q.lt_iff_le_not_le.mpr
              ⟨hx_nonneg e, fun hle => hne (Q.le_antisymm hle (hx_nonneg e))⟩
          have hx_lt_one : ∀ e : Fin m, E_act e = true → x e < (1 : Q) := by
            intro e hEe
            have hne : x e ≠ 1 := fun h1 => hstrict_frac ⟨e, hEe, Or.inr h1⟩
            exact Q.lt_iff_le_not_le.mpr
              ⟨hx_le_one e, fun hge => hne (Q.le_antisymm (hx_le_one e) hge)⟩
          -- Uncross tight rank subsets of `E_act` into a strict chain `C`
          let Tight : (Fin m → Bool) → Prop := fun A => sumSubsetQ x A = Q.ofNat (M.rank A)
          have ⟨C, hC_chain, hC_spans⟩ := matroid_chain_uncrossing (E_act := E_act) hx_base.1
          -- Build `Z_rows` (standard basis vectors for inactive coordinates)
          let Z_list : List (Fin m) := (List.finRange m).filter (fun e => !E_act e)
          let Z_rows : List (Vec m) := Z_list.map stdBasis
          have hZ_lin : LinIndep Z_rows :=
            linIndep_stdBasis_list (noDup_filter _ (noDup_finRange m))
          have hZ_len : Z_rows.length = setCard (setCompl E_act) := by
            unfold Z_rows Z_list setCard setCompl
            rw [List.length_map, length_filter_eq_countP]
          let baseRows : List (Vec m) := C.reverse.map chi ++ Z_rows
          have hbase_lin : LinIndep baseRows := by
            apply linIndep_chain_above C setEmpty Z_rows hZ_lin _ hC_chain
            · intro A hAC
              have hne : NonemptySet A := (isChain_mem_props hC_chain A hAC).1
              have ⟨e, hAe⟩ := hne
              exact ⟨(fun _ h => by cases h), e, hAe, rfl⟩
            · intro b hb e hEe _
              have ⟨e', he', hbe'⟩ := List.mem_map.mp hb
              have he'F : E_act e' = false := by
                have hf := (List.mem_filter.mp he').2
                cases h : E_act e'
                · rfl
                · rw [h] at hf; cases hf
              rw [← hbe']
              unfold stdBasis
              have hne : (e == e') = false := by
                cases h : (e == e')
                · rfl
                · rw [beq_iff_eq.mp h, he'F] at hEe; cases hEe
              rw [hne]; rfl
          -- Greedily extend `baseRows` with tight active vertex rows
          let W_tight_list : List (Fin n) :=
            (List.finRange n).filter (fun v => W_act v && decide (dot (rowW_act v) x = Q.ofNat (T v)))
          have hW_tight_nd : NoDup W_tight_list := noDup_filter _ (noDup_finRange n)
          have ⟨W', hW'_nd, hW'_sub, hL_lin, hL_spans_W⟩ :=
            greedy_extend_basis rowW_act baseRows hbase_lin W_tight_list hW_tight_nd
          let L : List (Vec m) := W'.map rowW_act ++ baseRows
          -- Show every tight row of `cons` at `x` lies in `InSpan L`
          have hZ_in_L : ∀ j : Fin m, E_act j = false → stdBasis j ∈ L := by
            intro j hjE
            have hjZ : stdBasis j ∈ Z_rows :=
              List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_finRange j, by simp [hjE]⟩)
            exact List.mem_append_right _ (List.mem_append_right _ hjZ)
          have hchi_in_L : ∀ A : Fin m → Bool, Tight A → InSpan L (chi A) := by
            intro A hAt
            let A' : Fin m → Bool := setInter A E_act
            have hA'_sub : setSub A' E_act := fun e he => ((Bool.and_eq_true _ _).mp he).2
            have hA'_t : Tight A' := by
              unfold Tight A'
              rw [sumSubsetQ_inter_eq_of_zero_outside hx_zero A,
                  rank_inter_eq_of_loopMasked hmask A]
              exact hAt
            have hA'_in_C : InSpan (C.map chi) (chi A') := hC_spans A' hA'_sub hA'_t
            have hA'_in_L : InSpan L (chi A') := by
              apply inSpan_mono _ hA'_in_C
              intro v hv
              have ⟨X, hXC, hXv⟩ := List.mem_map.mp hv
              rw [← hXv]
              have hXrev : X ∈ C.reverse := List.mem_reverse.mpr hXC
              exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hXrev))
            have hdiff_in_L : InSpan L (fun e => chi A e - chi A' e) := by
              apply inSpan_vec_of_support
              intro j hne
              cases hEj : E_act j
              · exact hZ_in_L j hEj
              · exfalso
                apply hne
                unfold chi A' setInter
                rw [hEj, Bool.and_true, Q.sub_self]
            apply inSpan_congr (u := fun e => (chi A e - chi A' e) + chi A' e)
            · intro e; exact q_sub_add_cancel _ _
            · exact inSpan_add hdiff_in_L hA'_in_L
          have hB_in_L : ∀ a ∈ B, InSpan L a := by
            intro a ha
            have ⟨b, hp, htx⟩ := hB_tight a ha
            simp only [cons, List.mem_append] at hp
            rcases hp with h | h | h | h | h | h
            · -- `boxUp`: `(stdBasis j, 1)` cannot be tight
              exfalso
              have ⟨j, _, hjp⟩ := List.mem_map.mp h
              have ha_eq : a = stdBasis j := congrArg Prod.fst hjp.symm
              have hb_eq : b = 1 := congrArg Prod.snd hjp.symm
              rw [ha_eq, hb_eq, dot_stdBasis_left] at htx
              cases hEj : E_act j
              · rw [hx_zero j hEj] at htx; exact Q.zero_ne_one htx
              · exact hstrict_frac ⟨j, hEj, Or.inr htx⟩
            · -- `boxLo`: `(negVec (stdBasis j), 0)` tight implies `E_act j = false`
              have ⟨j, _, hjp⟩ := List.mem_map.mp h
              have ha_eq : a = negVec (stdBasis j) := congrArg Prod.fst hjp.symm
              have hb_eq : b = 0 := congrArg Prod.snd hjp.symm
              rw [ha_eq, hb_eq, dot_neg_left, dot_stdBasis_left] at htx
              have hxj0 : x j = 0 := by
                have h1 := congrArg Neg.neg htx
                rw [Q.neg_neg, Q.neg_zero] at h1; exact h1
              have hEj : E_act j = false := by
                cases hE : E_act j
                · rfl
                · exact absurd ⟨j, hE, Or.inl hxj0⟩ hstrict_frac
              rw [ha_eq]
              exact inSpan_neg (inSpan_mem (hZ_in_L j hEj))
            · -- `inactZero`: `(stdBasis j, 0)` with `E_act j = false`
              have ⟨j, hj, hjp⟩ := List.mem_map.mp h
              have ha_eq : a = stdBasis j := congrArg Prod.fst hjp.symm
              have hEj : E_act j = false := by
                have hf := (List.mem_filter.mp hj).2
                cases hE : E_act j
                · rfl
                · rw [hE] at hf; cases hf
              rw [ha_eq]; exact inSpan_mem (hZ_in_L j hEj)
            · -- `rankCons`: `(chi A, Q.ofNat (M.rank A))`
              have ⟨A, _, hAp⟩ := List.mem_map.mp h
              have ha_eq : a = chi A := congrArg Prod.fst hAp.symm
              have hb_eq : b = Q.ofNat (M.rank A) := congrArg Prod.snd hAp.symm
              rw [ha_eq, hb_eq, dot_chi_left] at htx
              rw [ha_eq]; exact hchi_in_L A htx
            · -- `baseLo`: `(negVec (chi setUniv), -Q.ofNat (M.rank setUniv))`
              simp only [baseLo, List.mem_singleton] at h
              have ha_eq : a = negVec (chi setUniv) := congrArg Prod.fst h
              rw [ha_eq]
              have huniv_t : Tight setUniv := by
                unfold Tight; rw [sumSubsetQ_univ]; exact hx_base.2
              exact inSpan_neg (hchi_in_L setUniv huniv_t)
            · -- `degCons`: `(rowW_act v, Q.ofNat (T v))`
              have ⟨v, hv, hvp⟩ := List.mem_map.mp h
              have hvW : W_act v = true := (List.mem_filter.mp hv).2
              have ha_eq : a = rowW_act v := congrArg Prod.fst hvp.symm
              have hb_eq : b = Q.ofNat (T v) := congrArg Prod.snd hvp.symm
              rw [ha_eq, hb_eq] at htx
              have hv_tight : v ∈ W_tight_list :=
                List.mem_filter.mpr ⟨mem_finRange v, by rw [hvW, decide_eq_true htx]; rfl⟩
              rw [ha_eq]; exact hL_spans_W v hv_tight
          -- Deduce `W'.length + C.length = setCard E_act`
          have hL_spans_all : ∀ u : Vec m, InSpan L u := fun u =>
            inSpan_trans hB_in_L (spans_of_linIndep_eq_m hB_lin hB_len u)
          have hL_len : L.length = m := length_eq_m_of_linIndep_spans hL_lin hL_spans_all
          have hcount_eq : W'.length + C.length = setCard E_act := by
            have hL_calc : L.length = W'.length + C.length + setCard (setCompl E_act) := by
              unfold L baseRows
              rw [List.length_append, List.length_append, List.length_map, List.length_map,
                  List.length_reverse, hZ_len]
              omega
            have hcompl := setCard_compl E_act
            omega
          -- 6-Token Charging Contradiction: find `v0 ∈ W'` with `∑_e rowW_act v0 e * (1 - x e) < 6`
          have hex_drop : ∃ v0 ∈ W',
              sumFinQ m (fun e => rowW_act v0 e * ((1 : Q) - x e)) < Q.ofNat 6 := by
            cases Classical.em
                (∃ v0 ∈ W', sumFinQ m (fun e => rowW_act v0 e * ((1 : Q) - x e)) < Q.ofNat 6) with
            | inl h => exact h
            | inr hall_ge =>
              exfalso
              have hge6 : ∀ v ∈ W',
                  Q.ofNat 6 ≤ sumFinQ m (fun e => rowW_act v e * ((1 : Q) - x e)) := by
                intro v hv
                exact Q.not_lt.mp (fun hlt => hall_ge ⟨v, hv, hlt⟩)
              -- Sum over `W'`
              have hW'_sum :
                  Q.ofNat (6 * W'.length) ≤
                  sumFinQ m (fun e => listSumQ W' (fun v => rowW_act v e) * ((1 : Q) - x e)) := by
                have h1 : Q.ofNat (6 * W'.length) = listSumQ W' (fun _ => Q.ofNat 6) := by
                  rw [listSumQ_ofNat, listSumNat_const]
                have h2 : listSumQ W' (fun _ => Q.ofNat 6) ≤
                    listSumQ W' (fun v => sumFinQ m (fun e => rowW_act v e * ((1 : Q) - x e))) :=
                  listSumQ_le hge6
                have h3 :
                    listSumQ W' (fun v => sumFinQ m (fun e => rowW_act v e * ((1 : Q) - x e))) =
                    sumFinQ m (fun e => listSumQ W' (fun v => rowW_act v e) * ((1 : Q) - x e)) := by
                  simp only [sumFinQ_eq_listSumQ]
                  rw [listSumQ_swap]
                  apply listSumQ_congr
                  intro e _
                  exact listSumQ_mul_right W' (fun v => rowW_act v e) ((1 : Q) - x e)
                rw [h1, ← h3]; exact h2
              -- Chain contribution
              let A_top : Fin m → Bool := chainTop C
              have hA_top_sub : setSub A_top E_act := chainTop_sub hC_chain
              have hC_sum :
                  Q.ofNat (6 * C.length) ≤
                  sumFinQ m (fun e => if A_top e then Q.ofNat 6 * x e else 0) := by
                have hrk : C.length ≤ M.rank A_top := chain_length_le_rank_top hx_pos hC_chain
                have hle1 : Q.ofNat (6 * C.length) ≤ Q.ofNat (6 * M.rank A_top) :=
                  Q.ofNat_le_ofNat.mpr (Nat.mul_le_mul_left 6 hrk)
                have htop_eq : Q.ofNat (M.rank A_top) = sumSubsetQ x A_top := by
                  cases Classical.em (C = []) with
                  | inl hnil =>
                    have hA0 : A_top = setEmpty := by unfold A_top; rw [hnil]; rfl
                    rw [hA0, M.rank_empty, sumSubsetQ_empty, Q.ofNat_zero]
                  | inr hne =>
                    have hmem : A_top ∈ C := chainTop_mem_of_ne_nil hne
                    exact (isChain_mem_props hC_chain A_top hmem).2.2.symm
                have hmul_eq : Q.ofNat (6 * M.rank A_top) =
                    sumFinQ m (fun e => if A_top e then Q.ofNat 6 * x e else 0) := by
                  rw [Q.ofNat_mul, htop_eq]
                  unfold sumSubsetQ
                  rw [← sumFinQ_mul_left]
                  apply sumFinQ_congr
                  intro e
                  cases A_top e
                  · exact Q.mul_zero _
                  · rfl
                rw [← hmul_eq]; exact hle1
              -- Combine both sums
              let wSum : Fin m → Nat := fun e => listSumNat W' (fun v => W e v)
              have hwSum_le6 : ∀ e : Fin m, wSum e ≤ 6 := by
                intro e
                have hle1 : wSum e ≤ sumFin n (fun v => W e v) := by
                  unfold wSum
                  rw [sumFin_eq_listSumNat]
                  exact listSumNat_le_of_noDup_sub hW'_nd (fun v _ => mem_finRange v) (fun v => W e v)
                exact Nat.le_trans hle1 (hW_sum e)
              have hlistW_eq : ∀ e : Fin m,
                  listSumQ W' (fun v => rowW_act v e) =
                  if E_act e then Q.ofNat (wSum e) else 0 := by
                intro e
                cases hEe : E_act e
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact Eq.trans
                    (listSumQ_congr (g := fun _ => 0) (fun v _ => by unfold rowW_act; simp only [hEe, Bool.false_eq_true, ↓reduceIte]))
                    (listSumQ_zero W')
                · simp only [↓reduceIte]
                  unfold wSum
                  rw [← listSumQ_ofNat]
                  apply listSumQ_congr
                  intro v _; unfold rowW_act; simp only [hEe, ↓reduceIte]
              let lhsF : Fin m → Q := fun e =>
                (if A_top e then Q.ofNat 6 * x e else 0) +
                (if E_act e then Q.ofNat (wSum e) * ((1 : Q) - x e) else 0)
              let rhsF : Fin m → Q := fun e => if E_act e then Q.ofNat 6 else 0
              have hlhs_le_rhs : ∀ e : Fin m, lhsF e ≤ rhsF e := by
                intro e
                unfold lhsF rhsF
                cases hEe : E_act e
                · have hAtF : A_top e = false := by
                    cases h : A_top e
                    · rfl
                    · rw [hA_top_sub e h] at hEe; cases hEe
                  rw [hAtF]; simp [Q.add_zero, Q.le_refl]
                · simp only [↓reduceIte]
                  have h1 : (if A_top e then Q.ofNat 6 * x e else 0) ≤ Q.ofNat 6 * x e := by
                    cases A_top e
                    · exact Q.le_of_lt (Q.mul_pos (Q.ofNat_pos (by omega)) (hx_pos e hEe))
                    · exact Q.le_refl _
                  have h2 : Q.ofNat (wSum e) * ((1 : Q) - x e) ≤ Q.ofNat 6 * ((1 : Q) - x e) :=
                    Q.mul_le_mul_of_nonneg_right (Q.ofNat_le_ofNat.mpr (hwSum_le6 e))
                      (Q.le_of_lt (Q.sub_pos.mpr (hx_lt_one e hEe)))
                  have hsum6 : Q.ofNat 6 * x e + Q.ofNat 6 * ((1 : Q) - x e) = Q.ofNat 6 := by
                    rw [← Q.left_distrib, Q.add_comm (x e), q_sub_add_cancel, Q.mul_one]
                  have hadd := Q.add_le_add h1 h2
                  rw [hsum6] at hadd
                  exact hadd
              have hsum_rhs_le_lhs : sumFinQ m rhsF ≤ sumFinQ m lhsF := by
                have hrhs_eq : sumFinQ m rhsF = Q.ofNat (6 * setCard E_act) := by
                  unfold rhsF setCard
                  have hcongr : sumFinQ m (fun e => if E_act e then Q.ofNat 6 else 0) =
                      sumFinQ m (fun e => Q.ofNat (if E_act e then 6 else 0)) := by
                    apply sumFinQ_congr; intro e; cases E_act e <;> simp [Q.ofNat_zero]
                  rw [hcongr, sumFinQ_ofNat, sumFin_eq_listSumNat, listSumNat_countP_mul]
                have hlhs_eq : sumFinQ m lhsF =
                    sumFinQ m (fun e => if A_top e then Q.ofNat 6 * x e else 0) +
                    sumFinQ m (fun e => listSumQ W' (fun v => rowW_act v e) * ((1 : Q) - x e)) := by
                  unfold lhsF
                  rw [sumFinQ_add]
                  congr 1
                  apply sumFinQ_congr
                  intro e
                  rw [hlistW_eq e]
                  cases E_act e
                  · simp [Q.zero_mul]
                  · rfl
                rw [hrhs_eq, hlhs_eq, ← hcount_eq, Nat.mul_add, Q.ofNat_add, Q.add_comm]
                exact Q.add_le_add hC_sum hW'_sum
              have hall_eq : ∀ e : Fin m, lhsF e = rhsF e := fun e =>
                listSumQ_eq_of_le_of_sum_le
                  (fun i _ => hlhs_le_rhs i) hsum_rhs_le_lhs e (mem_finRange e)
              -- Equality forces `A_top = E_act` and `wSum e = 6` on all active `e`
              have hA_top_eq : ∀ e : Fin m, E_act e = true → A_top e = true ∧ wSum e = 6 := by
                intro e hEe
                have heq := hall_eq e
                unfold lhsF rhsF at heq
                simp only [hEe, ↓reduceIte] at heq
                have h6x_pos : (0 : Q) < Q.ofNat 6 * x e :=
                  Q.mul_pos (Q.ofNat_pos (by omega)) (hx_pos e hEe)
                have h1x_pos : (0 : Q) < (1 : Q) - x e := Q.sub_pos.mpr (hx_lt_one e hEe)
                have hsum6 : Q.ofNat 6 * x e + Q.ofNat 6 * ((1 : Q) - x e) = Q.ofNat 6 := by
                  rw [← Q.left_distrib, Q.add_comm (x e), q_sub_add_cancel, Q.mul_one]
                have hAtT : A_top e = true := by
                  cases hAt : A_top e
                  · exfalso
                    simp only [hAt, Bool.false_eq_true, ↓reduceIte, Q.zero_add] at heq
                    have hle := Q.mul_le_mul_of_nonneg_right
                      (Q.ofNat_le_ofNat.mpr (hwSum_le6 e)) (Q.le_of_lt h1x_pos)
                    have hlt : Q.ofNat (wSum e) * ((1 : Q) - x e) < Q.ofNat 6 := by
                      rw [← hsum6]
                      have h0 : (0 : Q) + Q.ofNat 6 * ((1 : Q) - x e) <
                          Q.ofNat 6 * x e + Q.ofNat 6 * ((1 : Q) - x e) :=
                        Q.add_lt_add_right h6x_pos _
                      rw [Q.zero_add] at h0
                      exact Q.lt_of_le_of_lt hle h0
                    exact Q.ne_of_lt hlt heq
                  · rfl
                have hw6 : wSum e = 6 := by
                  have hle6 := hwSum_le6 e
                  cases Nat.lt_or_eq_of_le hle6 with
                  | inr h6 => exact h6
                  | inl hlt6 =>
                    exfalso
                    simp only [hAtT, ↓reduceIte] at heq
                    have hltQ : Q.ofNat (wSum e) * ((1 : Q) - x e) <
                        Q.ofNat 6 * ((1 : Q) - x e) :=
                      Q.mul_lt_mul_of_pos_right (Q.ofNat_lt_ofNat.mpr hlt6) h1x_pos
                    have hlt_tot :
                        Q.ofNat 6 * x e + Q.ofNat (wSum e) * ((1 : Q) - x e) < Q.ofNat 6 := by
                      have hadd := Q.add_lt_add_left hltQ (Q.ofNat 6 * x e)
                      rw [hsum6] at hadd
                      exact hadd
                    exact Q.ne_of_lt hlt_tot heq
                exact ⟨hAtT, hw6⟩
              -- Pick an active edge `e0` to witness `C ≠ []` and derive linear-independence contradiction
              have ⟨e0, hEe0⟩ := (setCard_pos_iff E_act).mp hEpos
              have hC_ne : C ≠ [] := by
                intro hnil
                have hAt0 : A_top e0 = true := (hA_top_eq e0 hEe0).1
                have hA0 : A_top = setEmpty := by unfold A_top; rw [hnil]; rfl
                rw [hA0] at hAt0; cases hAt0
              let u : Vec m := fun e => Q.ofNat 6 * chi A_top e
              have hu_in_base : InSpan baseRows u := by
                have hmem : chi A_top ∈ baseRows :=
                  List.mem_append_left _ (List.mem_map_of_mem
                    (List.mem_reverse.mpr (chainTop_mem_of_ne_nil hC_ne)))
                exact inSpan_smul (Q.ofNat 6) (inSpan_mem hmem)
              have hu_in_W' : InSpan (W'.map rowW_act) u := by
                apply inSpan_congr (u := fun e => listSumQ W' (fun v => rowW_act v e)) _
                  (inSpan_listSumQ rowW_act W')
                intro e
                rw [hlistW_eq e]
                unfold u chi
                cases hEe : E_act e
                · have hAtF : A_top e = false := by
                    cases h : A_top e
                    · rfl
                    · rw [hA_top_sub e h] at hEe; cases hEe
                  simp only [hAtF, Bool.false_eq_true, ↓reduceIte, Q.mul_zero]
                · have ⟨hAtT, hw6⟩ := hA_top_eq e hEe
                  simp only [hAtT, hw6, ↓reduceIte, Q.mul_one]
              have hu_zero : u e0 = 0 := linIndep_disj_span hL_lin hu_in_W' hu_in_base e0
              unfold u chi at hu_zero
              simp only [(hA_top_eq e0 hEe0).1, ↓reduceIte, Q.mul_one] at hu_zero
              exact q_ofNat_ne_zero (by omega) hu_zero
          -- Drop `v0` from `W_act` and recurse!
          have ⟨v0, hv0_mem, hv0_lt⟩ := hex_drop
          have hv0_tight_mem : v0 ∈ W_tight_list := hW'_sub v0 hv0_mem
          have hv0_filt := (List.mem_filter.mp hv0_tight_mem).2
          have hv0_W : W_act v0 = true := ((Bool.and_eq_true _ _).mp hv0_filt).1
          have hv0_eq : dot (rowW_act v0) x = Q.ofNat (T v0) :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp hv0_filt).2
          have hv0_sum_lt : sumSet E_act (fun e => W e v0) < T v0 + 6 := by
            apply Q.ofNat_lt_ofNat.mp
            rw [Q.ofNat_add]
            have hsum_split :
                Q.ofNat (sumSet E_act (fun e => W e v0)) =
                dot (rowW_act v0) x + sumFinQ m (fun e => rowW_act v0 e * ((1 : Q) - x e)) := by
              unfold dot sumSet
              rw [← sumFinQ_add, ← sumFinQ_ofNat]
              apply sumFinQ_congr
              intro e
              unfold rowW_act
              cases E_act e
              · simp [Q.ofNat_zero, Q.zero_mul, Q.add_zero]
              · simp only [↓reduceIte]
                rw [← Q.left_distrib, Q.add_comm (x e), q_sub_add_cancel, Q.mul_one]
            rw [hsum_split, hv0_eq]
            exact Q.add_lt_add_left hv0_lt _
          have hv0_bound :
              sumSet E_act (fun e => W e v0) ≤ T v0 + if evenV v0 then 4 else 5 := by
            cases hev : evenV v0
            · simp; omega
            · simp only [↓reduceIte]
              have ⟨hTev, hWev⟩ := hW_even v0 hv0_W hev
              have hs_ev : sumSet E_act (fun e => W e v0) % 2 = 0 := by
                unfold sumSet
                rw [sumFin_eq_listSumNat]
                apply listSumNat_even
                intro e _
                cases E_act e
                · rfl
                · exact hWev e
              omega
          let W_act' : Fin n → Bool := fun v => W_act v && (v != v0)
          have hW'_lt : setCard W_act' < setCard W_act := by
            apply setCard_lt (fun v hv => ((Bool.and_eq_true _ _).mp hv).1)
            refine ⟨v0, hv0_W, ?_⟩
            simp
          have hmeas' : setCard E_act + setCard W_act' < meas := by omega
          have ⟨F, hF_base, hF_deg⟩ :=
            ih _ hmeas' M E_act W_act' T x rfl hmask hx_zero
              (fun v hv => hW_even v ((Bool.and_eq_true _ _).mp hv).1)
              hx_base (fun v hv => hx_deg v ((Bool.and_eq_true _ _).mp hv).1)
          refine ⟨F, hF_base, fun v hvW => ?_⟩
          cases Classical.em (v = v0) with
          | inl hvv0 =>
            rw [hvv0]
            exact Nat.le_trans (sumSet_le_of_sub (hmask F hF_base.1) _) hv0_bound
          | inr hvne =>
            have hvW' : W_act' v = true := by
              unfold W_act'
              rw [hvW, bne_eq_true_of_ne hvne]; rfl
            exact hF_deg v hvW'

/-- **Contract 4 (`weighted_kls_rounding` — Lemma 3.2):**
Given a matroid `M` on `Fin m`, integer vertex weights `W e v` with `∑_v W e v ≤ 6`,
active tight vertex set `W_act`, evenness flag `evenV`, targets `T v`, and a fractional
base `y ∈ P_base(M)` satisfying `∑_e W e v * y e ≤ T v` for all `v ∈ W_act`,
there exists an integral base `F` of `M` satisfying
`∑_{e ∈ F} W e v ≤ T v + (if evenV v then 4 else 5)` for all `v ∈ W_act`. -/
theorem weighted_kls_rounding
    {m n : Nat} (M : Matroid m)
    (W : Fin m → Fin n → Nat)
    (W_act : Fin n → Bool)
    (evenV : Fin n → Bool)
    (T : Fin n → Nat)
    (y : Fin m → Q)
    (hW_sum : ∀ e : Fin m, sumFin n (fun v => W e v) ≤ 6)
    (hW_even : ∀ v : Fin n, W_act v = true → evenV v = true →
      T v % 2 = 0 ∧ ∀ e : Fin m, W e v % 2 = 0)
    (hy_base : InBasePolytope M y)
    (hy_deg : ∀ v : Fin n, W_act v = true →
      sumFinQ m (fun e => Q.ofNat (W e v) * y e) ≤ Q.ofNat (T v)) :
    ∃ F : Fin m → Bool,
      M.IsBase F ∧
      ∀ v : Fin n, W_act v = true →
        sumSet F (fun e => W e v) ≤ T v + if evenV v then 4 else 5 :=
  weighted_kls_rounding_loop W evenV hW_sum (setCard (setUniv (m := m)) + setCard W_act)
    M setUniv W_act T y rfl
    (fun _ _ _ _ => rfl)
    (fun _ h => by cases h)
    hW_even hy_base hy_deg

/-- Scaled-integer convenience corollary of `weighted_kls_rounding`:
if `yHat : Fin m → Nat` is a `D`-scaled fractional base (`0 < D`), produces the same integral base. -/
theorem weighted_kls_rounding_scaled
    {m n : Nat} (M : Matroid m)
    (W : Fin m → Fin n → Nat)
    (W_act : Fin n → Bool)
    (evenV : Fin n → Bool)
    (T : Fin n → Nat)
    (D : Nat) (hD : 0 < D)
    (yHat : Fin m → Nat)
    (hW_sum : ∀ e : Fin m, sumFin n (fun v => W e v) ≤ 6)
    (hW_even : ∀ v : Fin n, W_act v = true → evenV v = true →
      T v % 2 = 0 ∧ ∀ e : Fin m, W e v % 2 = 0)
    (hy_indep : ∀ A : Fin m → Bool, sumSet A yHat ≤ D * M.rank A)
    (hy_base : sumFin m yHat = D * M.rank setUniv)
    (hy_deg : ∀ v : Fin n, W_act v = true →
      sumFin m (fun e => W e v * yHat e) ≤ D * T v) :
    ∃ F : Fin m → Bool,
      M.IsBase F ∧
      ∀ v : Fin n, W_act v = true →
        sumSet F (fun e => W e v) ≤ T v + if evenV v then 4 else 5 := by
  let y : Fin m → Q := fun e => Q.ofNat (yHat e) / Q.ofNat D
  have hDpos : (0 : Q) < Q.ofNat D := Q.ofNat_pos hD
  have hDne : Q.ofNat D ≠ 0 := (Q.ne_of_lt hDpos).symm
  have hy_in_base : InBasePolytope M y := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e; exact Q.div_nonneg (Q.ofNat_nonneg _) (Q.ofNat_nonneg _)
    · intro A
      have hsum : sumSubsetQ y A = Q.ofNat (sumSet A yHat) / Q.ofNat D := by
        unfold sumSubsetQ sumSet y
        rw [← sumFinQ_ofNat, Q.div_eq_mul_inv, ← sumFinQ_mul_right]
        apply sumFinQ_congr
        intro e
        cases A e
        · simp only [Bool.false_eq_true, ↓reduceIte, Q.ofNat_zero, Q.zero_mul]
        · simp only [↓reduceIte, Q.div_eq_mul_inv]
      rw [hsum, Q.div_le_iff hDpos, Q.mul_comm, ← Q.ofNat_mul]
      exact Q.ofNat_le_ofNat.mpr (hy_indep A)
    · have hsum : sumFinQ m y = Q.ofNat (sumFin m yHat) / Q.ofNat D := by
        unfold y
        rw [← sumFinQ_ofNat, Q.div_eq_mul_inv, ← sumFinQ_mul_right]
        apply sumFinQ_congr
        intro e; exact Q.div_eq_mul_inv _ _
      rw [hsum, hy_base, Q.ofNat_mul, Q.mul_comm (Q.ofNat D), Q.div_eq_mul_inv,
          Q.mul_assoc, Q.mul_inv_cancel hDne, Q.mul_one]
  have hy_degQ : ∀ v : Fin n, W_act v = true →
      sumFinQ m (fun e => Q.ofNat (W e v) * y e) ≤ Q.ofNat (T v) := by
    intro v hv
    have hsum : sumFinQ m (fun e => Q.ofNat (W e v) * y e) =
        Q.ofNat (sumFin m (fun e => W e v * yHat e)) / Q.ofNat D := by
      unfold y
      rw [← sumFinQ_ofNat, Q.div_eq_mul_inv, ← sumFinQ_mul_right]
      apply sumFinQ_congr
      intro e
      rw [Q.div_eq_mul_inv, ← Q.mul_assoc, ← Q.ofNat_mul]
    rw [hsum, Q.div_le_iff hDpos, Q.mul_comm, ← Q.ofNat_mul]
    exact Q.ofNat_le_ofNat.mpr (hy_deg v hv)
  exact weighted_kls_rounding M W W_act evenV T y hW_sum hW_even hy_in_base hy_degQ

end Kriesell
