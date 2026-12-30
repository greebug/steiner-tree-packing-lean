/-
  Kriesell/Rat.lean (prototype: work/WS3_Rat_Proto.lean)
  Self-contained exact rational numbers `Kriesell.Q` with full ordered-field API
  for Claims B and C (shared by WS3 and WS4).

  Pure Lean 4.37.0 core (`Init` only): ZERO Mathlib, ZERO external dependencies,
  ZERO `sorry`, ZERO custom axioms, ZERO `native_decide`.
-/

namespace Kriesell

/-! ## 1. Elementary `Int` Helpers (Pure `Init`) -/

private theorem natCast_one : ((1 : Nat) : Int) = 1 := rfl

private theorem natCast_mul (m n : Nat) :
    ((m * n : Nat) : Int) = (m : Int) * (n : Int) := rfl

private theorem natCast_add (m n : Nat) :
    ((m + n : Nat) : Int) = (m : Int) + (n : Int) := rfl

private theorem imul_lc (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ha' : ((a.natAbs : Nat) : Int) = a := by omega
  have hb' : ((b.natAbs : Nat) : Int) = b := by omega
  have hm : 0 < a.natAbs := by omega
  have hn : 0 < b.natAbs := by omega
  have hmn : 0 < a.natAbs * b.natAbs := Nat.mul_pos hm hn
  rw [← ha', ← hb', ← natCast_mul]
  omega

private theorem int_mul_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  cases Decidable.em (a = 0) with
  | inl ha0 => subst ha0; rw [Int.zero_mul]; omega
  | inr ha0 =>
    cases Decidable.em (b = 0) with
    | inl hb0 => subst hb0; rw [Int.mul_zero]; omega
    | inr hb0 =>
      have h := int_mul_pos (by omega : 0 < a) (by omega : 0 < b)
      omega

private theorem int_mul_lt_mul_of_pos_right {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h1 : 0 < (b - a) * c := int_mul_pos (by omega) hc
  rw [Int.sub_mul] at h1
  omega

private theorem int_mul_le_mul_of_nonneg_right {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ (b - a) * c := int_mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h1
  omega

private theorem int_le_of_mul_le_mul_right {a b c : Int} (h : a * c ≤ b * c) (hc : 0 < c) :
    a ≤ b := by
  cases Decidable.em (a ≤ b) with
  | inl hle => exact hle
  | inr hnle =>
    have hlt : b * c < a * c := int_mul_lt_mul_of_pos_right (by omega) hc
    omega

private theorem int_eq_of_mul_eq_mul_right {a b c : Int} (h : a * c = b * c) (hc : 0 < c) :
    a = b := by
  have h1 : a ≤ b := int_le_of_mul_le_mul_right (by omega) hc
  have h2 : b ≤ a := int_le_of_mul_le_mul_right (by omega) hc
  omega

private theorem int_mul_eq_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases Decidable.em (a = 0) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    cases Decidable.em (b = 0) with
    | inl hb => exact Or.inr hb
    | inr hb =>
      exfalso
      cases Decidable.em (0 < a) with
      | inl hap =>
        cases Decidable.em (0 < b) with
        | inl hbp => have := int_mul_pos hap hbp; omega
        | inr hbn =>
          have h1 := int_mul_pos hap (by omega : 0 < -b)
          rw [Int.mul_neg] at h1
          omega
      | inr han =>
        cases Decidable.em (0 < b) with
        | inl hbp =>
          have h1 := int_mul_pos (by omega : 0 < -a) hbp
          rw [Int.neg_mul] at h1
          omega
        | inr hbn =>
          have h1 := int_mul_pos (by omega : 0 < -a) (by omega : 0 < -b)
          rw [Int.neg_mul, Int.mul_neg] at h1
          omega

/-! ## 2. Raw Fractions and Quotient Construction of `Q` -/

private structure RawQ where
  num : Int
  den : Nat
  den_pos : 0 < den

private abbrev rawEq (a b : RawQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

private theorem rawEq_refl (a : RawQ) : rawEq a a := rfl

private theorem rawEq_symm {a b : RawQ} (h : rawEq a b) : rawEq b a := h.symm

private theorem rawEq_trans {a b c : RawQ} (hab : rawEq a b) (hbc : rawEq b c) : rawEq a c := by
  dsimp only [rawEq] at hab hbc ⊢
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  apply int_eq_of_mul_eq_mul_right _ hbd
  calc
    a.num * (c.den : Int) * (b.den : Int)
      = a.num * (b.den : Int) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = b.num * (a.den : Int) * (c.den : Int) := by rw [hab]
    _ = b.num * (c.den : Int) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = c.num * (b.den : Int) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

private instance rawSetoid : Setoid RawQ where
  r := rawEq
  iseqv := ⟨rawEq_refl, rawEq_symm, rawEq_trans⟩

/-- Exact rational numbers, quotient of `(num : Int, den : Nat, 0 < den)` by cross-multiplication. -/
def Q : Type := Quotient rawSetoid

namespace Q

private abbrev mkRaw (a : RawQ) : Q := Quotient.mk rawSetoid a

private def lift1 {β : Sort u} (f : RawQ → β)
    (h : ∀ a b : RawQ, rawEq a b → f a = f b) : Q → β :=
  Quotient.lift f h

private def lift2 {β : Sort u} (f : RawQ → RawQ → β)
    (h : ∀ a1 a2 b1 b2 : RawQ, rawEq a1 a2 → rawEq b1 b2 → f a1 b1 = f a2 b2) :
    Q → Q → β :=
  lift1
    (fun a => lift1 (fun b => f a b) (fun _ _ hb => h a a _ _ (rawEq_refl a) hb))
    (fun a1 a2 ha => funext fun q2 => by
      have ⟨b, hb⟩ := Quotient.exists_rep q2
      subst hb
      exact h a1 a2 b b ha (rawEq_refl b))

private theorem sound_raw {a b : RawQ} (h : rawEq a b) : mkRaw a = mkRaw b :=
  Quotient.sound h

private theorem exact_raw {a b : RawQ} (h : mkRaw a = mkRaw b) : rawEq a b :=
  Quotient.exact h

/-! ## 3. Constructors and Field Operations -/

def mk (num : Int) (den : Nat) (h : 0 < den) : Q :=
  mkRaw ⟨num, den, h⟩

def ofInt (z : Int) : Q :=
  mkRaw ⟨z, 1, Nat.zero_lt_one⟩

def ofNat (n : Nat) : Q :=
  mkRaw ⟨(n : Int), 1, Nat.zero_lt_one⟩

instance (n : Nat) : OfNat Q n where
  ofNat := Q.ofNat n

instance : Inhabited Q := ⟨0⟩

private def rawNeg (a : RawQ) : RawQ :=
  ⟨-a.num, a.den, a.den_pos⟩

private theorem rawNeg_congr {a b : RawQ} (h : rawEq a b) : rawEq (rawNeg a) (rawNeg b) := by
  dsimp only [rawEq] at h
  dsimp only [rawEq, rawNeg]
  rw [Int.neg_mul, Int.neg_mul, h]

def neg (a : Q) : Q :=
  lift1 (fun x => mkRaw (rawNeg x)) (fun _ _ h => sound_raw (rawNeg_congr h)) a

instance : Neg Q := ⟨Q.neg⟩

private def rawAdd (a b : RawQ) : RawQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

private theorem rawAdd_congr {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2) :
    rawEq (rawAdd a1 b1) (rawAdd a2 b2) := by
  dsimp only [rawEq] at ha hb
  dsimp only [rawEq, rawAdd]
  rw [natCast_mul, natCast_mul, Int.add_mul, Int.add_mul]
  have h1 :
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, imul_lc (b1.den : Int) (a2.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_comm (b1.den : Int) (b2.den : Int), Int.mul_assoc,
                imul_lc (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
  have h2 :
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    calc
      b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_comm (a2.den : Int) (b2.den : Int), Int.mul_assoc,
                imul_lc (a1.den : Int) (b2.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_comm (a1.den : Int) (a2.den : Int), Int.mul_assoc,
                imul_lc (b1.den : Int) (a2.den : Int),
                Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [h1, h2]

def add (a b : Q) : Q :=
  lift2 (fun x y => mkRaw (rawAdd x y))
    (fun _ _ _ _ ha hb => sound_raw (rawAdd_congr ha hb)) a b

instance : Add Q := ⟨Q.add⟩

def sub (a b : Q) : Q := a + (-b)

instance : Sub Q := ⟨Q.sub⟩

private def rawMul (a b : RawQ) : RawQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private theorem rawMul_congr {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2) :
    rawEq (rawMul a1 b1) (rawMul a2 b2) := by
  dsimp only [rawEq] at ha hb
  dsimp only [rawEq, rawMul]
  rw [natCast_mul, natCast_mul]
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
      = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc, imul_lc b1.num (a2.den : Int), ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, imul_lc (a1.den : Int) b2.num, ← Int.mul_assoc]

def mul (a b : Q) : Q :=
  lift2 (fun x y => mkRaw (rawMul x y))
    (fun _ _ _ _ ha hb => sound_raw (rawMul_congr ha hb)) a b

instance : Mul Q := ⟨Q.mul⟩

private def rawInv (a : RawQ) : RawQ :=
  if _h1 : 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else if _h2 : a.num < 0 then
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

private theorem rawInv_congr {a b : RawQ} (h : rawEq a b) : rawEq (rawInv a) (rawInv b) := by
  dsimp only [rawEq] at h
  have had : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hbd : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  dsimp only [rawEq, rawInv]
  split
  · next hap =>
    have hbp : 0 < b.num := by
      have hpos : 0 < b.num * (a.den : Int) := by rw [← h]; exact int_mul_pos hap hbd
      cases Decidable.em (0 < b.num) with
      | inl h1 => exact h1
      | inr h1 =>
        have hle := int_mul_le_mul_of_nonneg_right (by omega : b.num ≤ 0) (by omega : (0 : Int) ≤ (a.den : Int))
        rw [Int.zero_mul] at hle
        omega
    split
    · dsimp only
      have ha_abs : ((a.num.natAbs : Nat) : Int) = a.num := by omega
      have hb_abs : ((b.num.natAbs : Nat) : Int) = b.num := by omega
      rw [ha_abs, hb_abs, Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
    · omega
  · next hnap =>
    split
    · next han =>
      have hbn : b.num < 0 := by
        have hneg : b.num * (a.den : Int) < 0 := by
          rw [← h]
          have h1 := int_mul_pos (by omega : 0 < -a.num) hbd
          rw [Int.neg_mul] at h1
          omega
        cases Decidable.em (b.num < 0) with
        | inl h1 => exact h1
        | inr h1 =>
          have hge := int_mul_nonneg (by omega : 0 ≤ b.num) (by omega : (0 : Int) ≤ (a.den : Int))
          omega
      split
      · omega
      · dsimp only
        have ha_abs : ((a.num.natAbs : Nat) : Int) = -a.num := by omega
        have hb_abs : ((b.num.natAbs : Nat) : Int) = -b.num := by omega
        rw [ha_abs, hb_abs, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg,
            Int.mul_comm (a.den : Int), Int.mul_comm (b.den : Int), h]
    · next hnan =>
      have ha0 : a.num = 0 := by omega
      rw [ha0, Int.zero_mul] at h
      have hb0 : b.num = 0 := by
        cases int_mul_eq_zero h.symm with
        | inl h0 => exact h0
        | inr h0 => omega
      split
      · omega
      · split
        · omega
        · rfl

def inv (a : Q) : Q :=
  lift1 (fun x => mkRaw (rawInv x)) (fun _ _ h => sound_raw (rawInv_congr h)) a

def div (a b : Q) : Q := a * inv b

instance : Div Q := ⟨Q.div⟩

/-! ## 4. Order and Decidable Predicates -/

private abbrev rawLe (a b : RawQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

private abbrev rawLt (a b : RawQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem rawLe_imp {a1 a2 b1 b2 : RawQ}
    (ha : rawEq a1 a2) (hb : rawEq b1 b2) (hle : rawLe a1 b1) : rawLe a2 b2 := by
  dsimp only [rawEq] at ha hb
  dsimp only [rawLe] at hle ⊢
  have h1d : (0 : Int) < (a1.den : Int) := by have := a1.den_pos; omega
  have h2d : (0 : Int) < (b1.den : Int) := by have := b1.den_pos; omega
  have hprod : (0 : Int) < (a1.den : Int) * (b1.den : Int) := int_mul_pos h1d h2d
  apply int_le_of_mul_le_mul_right _ hprod
  have hlhs :
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    calc
      a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, imul_lc (b2.den : Int) (a1.den : Int),
                Int.mul_comm (b2.den : Int) (b1.den : Int), ← Int.mul_assoc]
      _ = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [← ha]
      _ = (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, imul_lc (a2.den : Int) (b1.den : Int), ← Int.mul_assoc]
  have hrhs :
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
      (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
    calc
      b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int))
        = (b2.num * (b1.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by
            rw [Int.mul_comm (a1.den : Int) (b1.den : Int), Int.mul_assoc,
                imul_lc (a2.den : Int) (b1.den : Int), ← Int.mul_assoc]
      _ = (b1.num * (b2.den : Int)) * ((a2.den : Int) * (a1.den : Int)) := by rw [← hb]
      _ = (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_comm (a2.den : Int) (a1.den : Int), Int.mul_assoc,
                imul_lc (b2.den : Int) (a1.den : Int),
                Int.mul_comm (b2.den : Int) (a2.den : Int), ← Int.mul_assoc]
  rw [hlhs, hrhs]
  have h2a : (0 : Int) < (a2.den : Int) := by have := a2.den_pos; omega
  have h2b : (0 : Int) < (b2.den : Int) := by have := b2.den_pos; omega
  have hpos2 := int_mul_pos h2a h2b
  exact int_mul_le_mul_of_nonneg_right hle (by omega)

private theorem rawLe_congr {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2) :
    rawLe a1 b1 = rawLe a2 b2 :=
  propext ⟨rawLe_imp ha hb, rawLe_imp (rawEq_symm ha) (rawEq_symm hb)⟩

private theorem rawLt_congr {a1 a2 b1 b2 : RawQ} (ha : rawEq a1 a2) (hb : rawEq b1 b2) :
    rawLt a1 b1 = rawLt a2 b2 := by
  have hle1 := rawLe_congr hb ha
  have hiff1 : rawLt a1 b1 ↔ ¬ rawLe b1 a1 := by dsimp only [rawLt, rawLe]; omega
  have hiff2 : rawLt a2 b2 ↔ ¬ rawLe b2 a2 := by dsimp only [rawLt, rawLe]; omega
  exact propext ⟨fun h => hiff2.mpr (by rw [← hle1]; exact hiff1.mp h),
                 fun h => hiff1.mpr (by rw [hle1]; exact hiff2.mp h)⟩

private def leQ : Q → Q → Prop :=
  lift2 rawLe (fun _ _ _ _ ha hb => rawLe_congr ha hb)

private def ltQ : Q → Q → Prop :=
  lift2 rawLt (fun _ _ _ _ ha hb => rawLt_congr ha hb)

instance : LE Q := ⟨leQ⟩
instance : LT Q := ⟨ltQ⟩

private theorem zero_eq_mk : (0 : Q) = mkRaw ⟨0, 1, Nat.zero_lt_one⟩ := rfl
private theorem one_eq_mk : (1 : Q) = mkRaw ⟨1, 1, Nat.zero_lt_one⟩ := rfl
private theorem ofNat_eq_mk (n : Nat) : ofNat n = mkRaw ⟨(n : Int), 1, Nat.zero_lt_one⟩ := rfl
private theorem ofInt_eq_mk (z : Int) : ofInt z = mkRaw ⟨z, 1, Nat.zero_lt_one⟩ := rfl
private theorem mk_eq_mk (num : Int) (den : Nat) (h : 0 < den) :
    mk num den h = mkRaw ⟨num, den, h⟩ := rfl
private theorem neg_mk (x : RawQ) : -(mkRaw x) = mkRaw (rawNeg x) := rfl
private theorem add_mk (x y : RawQ) : mkRaw x + mkRaw y = mkRaw (rawAdd x y) := rfl
private theorem mul_mk (x y : RawQ) : mkRaw x * mkRaw y = mkRaw (rawMul x y) := rfl
private theorem inv_mk (x : RawQ) : inv (mkRaw x) = mkRaw (rawInv x) := rfl
private theorem le_mk (x y : RawQ) : (mkRaw x ≤ mkRaw y) ↔ rawLe x y := Iff.rfl
private theorem lt_mk (x y : RawQ) : (mkRaw x < mkRaw y) ↔ rawLt x y := Iff.rfl

private def beqQ : Q → Q → Bool :=
  lift2 (fun a b => decide (rawEq a b)) (fun a1 a2 b1 b2 ha hb => by
    have hiff : rawEq a1 b1 ↔ rawEq a2 b2 :=
      ⟨fun h => rawEq_trans (rawEq_symm ha) (rawEq_trans h hb),
       fun h => rawEq_trans ha (rawEq_trans h (rawEq_symm hb))⟩
    cases h1 : decide (rawEq a1 b1) <;> cases h2 : decide (rawEq a2 b2)
    · rfl
    · exfalso
      have := hiff.mpr (of_decide_eq_true h2)
      rw [decide_eq_true this] at h1; cases h1
    · exfalso
      have := hiff.mp (of_decide_eq_true h1)
      rw [decide_eq_true this] at h2; cases h2
    · rfl)

private def bleQ : Q → Q → Bool :=
  lift2 (fun a b => decide (rawLe a b)) (fun a1 a2 b1 b2 ha hb => by
    have heq := rawLe_congr ha hb
    cases h1 : decide (rawLe a1 b1) <;> cases h2 : decide (rawLe a2 b2)
    · rfl
    · exfalso
      have : rawLe a1 b1 := heq ▸ of_decide_eq_true h2
      rw [decide_eq_true this] at h1; cases h1
    · exfalso
      have : rawLe a2 b2 := heq ▸ of_decide_eq_true h1
      rw [decide_eq_true this] at h2; cases h2
    · rfl)

private def bltQ : Q → Q → Bool :=
  lift2 (fun a b => decide (rawLt a b)) (fun a1 a2 b1 b2 ha hb => by
    have heq := rawLt_congr ha hb
    cases h1 : decide (rawLt a1 b1) <;> cases h2 : decide (rawLt a2 b2)
    · rfl
    · exfalso
      have : rawLt a1 b1 := heq ▸ of_decide_eq_true h2
      rw [decide_eq_true this] at h1; cases h1
    · exfalso
      have : rawLt a2 b2 := heq ▸ of_decide_eq_true h1
      rw [decide_eq_true this] at h2; cases h2
    · rfl)

private theorem beqQ_iff (a b : Q) : beqQ a b = true ↔ a = b := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  change decide (rawEq x y) = true ↔ mkRaw x = mkRaw y
  exact ⟨fun h => sound_raw (of_decide_eq_true h),
         fun h => decide_eq_true (exact_raw h)⟩

private theorem bleQ_iff (a b : Q) : bleQ a b = true ↔ a ≤ b := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [le_mk]
  change decide (rawLe x y) = true ↔ rawLe x y
  exact ⟨of_decide_eq_true, decide_eq_true⟩

private theorem bltQ_iff (a b : Q) : bltQ a b = true ↔ a < b := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [lt_mk]
  change decide (rawLt x y) = true ↔ rawLt x y
  exact ⟨of_decide_eq_true, decide_eq_true⟩

instance : DecidableEq Q := fun a b =>
  if h : beqQ a b = true then isTrue ((beqQ_iff a b).mp h)
  else isFalse (fun heq => h ((beqQ_iff a b).mpr heq))

instance (a b : Q) : Decidable (a ≤ b) :=
  if h : bleQ a b = true then isTrue ((bleQ_iff a b).mp h)
  else isFalse (fun hle => h ((bleQ_iff a b).mpr hle))

instance (a b : Q) : Decidable (a < b) :=
  if h : bltQ a b = true then isTrue ((bltQ_iff a b).mp h)
  else isFalse (fun hlt => h ((bltQ_iff a b).mpr hlt))

def min (a b : Q) : Q := if a ≤ b then a else b
def max (a b : Q) : Q := if a ≤ b then b else a

/-! ## 5. Field Axioms and Algebraic Lemmas -/

theorem add_comm (a b : Q) : a + b = b + a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [add_mk, add_mk]
  apply sound_raw
  dsimp only [rawEq, rawAdd]
  rw [Int.add_comm, Nat.mul_comm]

theorem add_assoc (a b c : Q) : a + b + c = a + (b + c) := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  have ⟨z, hz⟩ := Quotient.exists_rep c; subst hz
  rw [add_mk, add_mk, add_mk, add_mk]
  apply sound_raw
  dsimp only [rawEq, rawAdd]
  rw [Nat.mul_assoc]
  apply congrArg (· * ((x.den * (y.den * z.den) : Nat) : Int))
  rw [natCast_mul, natCast_mul, Int.add_mul, Int.add_mul]
  simp only [Int.mul_assoc]
  rw [Int.mul_comm (z.den : Int) (x.den : Int),
      Int.mul_comm (y.den : Int) (x.den : Int)]
  omega

theorem add_zero (a : Q) : a + 0 = a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [zero_eq_mk, add_mk]
  apply sound_raw
  dsimp only [rawEq, rawAdd]
  rw [Nat.mul_one, natCast_one, Int.mul_one, Int.zero_mul, Int.add_zero]

theorem zero_add (a : Q) : 0 + a = a := by
  rw [add_comm, add_zero]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [neg_mk, add_mk, zero_eq_mk]
  apply sound_raw
  dsimp only [rawEq, rawAdd, rawNeg]
  rw [Int.neg_mul, natCast_one, Int.mul_one, Int.zero_mul]
  omega

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a

theorem neg_neg (a : Q) : -(-a) = a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [neg_mk, neg_mk]
  apply sound_raw
  dsimp only [rawEq, rawNeg]
  have h : -(-x.num) = x.num := by omega
  rw [h]

theorem neg_zero : -(0 : Q) = 0 := by
  rw [zero_eq_mk, neg_mk]
  apply sound_raw
  dsimp only [rawEq, rawNeg]
  rfl

theorem mul_comm (a b : Q) : a * b = b * a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [mul_mk, mul_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul]
  rw [Int.mul_comm x.num y.num, Nat.mul_comm x.den y.den]

theorem mul_assoc (a b c : Q) : a * b * c = a * (b * c) := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  have ⟨z, hz⟩ := Quotient.exists_rep c; subst hz
  rw [mul_mk, mul_mk, mul_mk, mul_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul]
  rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc]

theorem mul_one (a : Q) : a * 1 = a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [one_eq_mk, mul_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul]
  rw [Int.mul_one, Nat.mul_one]

theorem one_mul (a : Q) : 1 * a = a := by
  rw [mul_comm, mul_one]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [zero_eq_mk, mul_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul]
  rw [Int.zero_mul, Int.zero_mul, Int.zero_mul]

theorem mul_zero (a : Q) : a * 0 = 0 := by
  rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  have ⟨z, hz⟩ := Quotient.exists_rep c; subst hz
  rw [add_mk, mul_mk, mul_mk, mul_mk, add_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul, rawAdd]
  simp only [natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 :
      x.num * (y.num * (z.den : Int)) *
        ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
      x.num * y.num * ((x.den : Int) * (z.den : Int)) *
        ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    simp only [Int.mul_assoc]
    apply congrArg (x.num * ·)
    apply congrArg (y.num * ·)
    rw [imul_lc (z.den : Int) (x.den : Int)]
    apply congrArg ((x.den : Int) * ·)
    apply congrArg ((z.den : Int) * ·)
    exact imul_lc (y.den : Int) (x.den : Int) (z.den : Int)
  have h2 :
      x.num * (z.num * (y.den : Int)) *
        ((x.den : Int) * (y.den : Int) * ((x.den : Int) * (z.den : Int))) =
      x.num * z.num * ((x.den : Int) * (y.den : Int)) *
        ((x.den : Int) * ((y.den : Int) * (z.den : Int))) := by
    simp only [Int.mul_assoc]
    apply congrArg (x.num * ·)
    apply congrArg (z.num * ·)
    rw [imul_lc (y.den : Int) (x.den : Int)]
    apply congrArg ((x.den : Int) * ·)
    apply congrArg ((y.den : Int) * ·)
    exact imul_lc (y.den : Int) (x.den : Int) (z.den : Int)
  rw [h1, h2]

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [neg_mk, mul_mk, mul_mk, neg_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul, rawNeg]
  rw [Int.neg_mul]

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem mul_sub (a b c : Q) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : Q) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem div_eq_mul_inv (a b : Q) : a / b = a * inv b := rfl

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have hne : x.num ≠ 0 := by
    intro h0
    apply ha
    rw [zero_eq_mk]
    apply sound_raw
    dsimp only [rawEq]
    rw [h0, Int.zero_mul, Int.zero_mul]
  rw [inv_mk, mul_mk, one_eq_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul, rawInv]
  split
  · next hpos =>
    dsimp only
    have habs : ((x.num.natAbs : Nat) : Int) = x.num := by omega
    rw [natCast_one, Int.mul_one, Int.one_mul, natCast_mul, habs, Int.mul_comm]
  · next hnpos =>
    split
    · next hneg =>
      dsimp only
      have habs : ((x.num.natAbs : Nat) : Int) = -x.num := by omega
      rw [natCast_one, Int.mul_one, Int.one_mul, natCast_mul, habs, Int.mul_neg, Int.mul_neg,
          Int.mul_comm x.num (x.den : Int)]
    · next hnneg => omega

theorem inv_mul_cancel {a : Q} (ha : a ≠ 0) : inv a * a = 1 := by
  rw [mul_comm, mul_inv_cancel ha]

theorem mul_div_cancel {a b : Q} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel hb, mul_one]

theorem div_mul_cancel {a b : Q} (hb : b ≠ 0) : b * (a / b) = a := by
  rw [mul_comm, mul_div_cancel hb]

theorem zero_ne_one : (0 : Q) ≠ 1 := by
  intro h
  rw [zero_eq_mk, one_eq_mk] at h
  have hraw := exact_raw h
  dsimp only [rawEq] at hraw
  omega

theorem one_ne_zero : (1 : Q) ≠ 0 := fun h => zero_ne_one h.symm

theorem mul_eq_zero {a b : Q} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    cases Decidable.em (a = 0) with
    | inl ha => exact Or.inl ha
    | inr ha =>
      right
      have h1 : inv a * (a * b) = inv a * 0 := congrArg (inv a * ·) h
      rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, zero_mul]
    | inr hb => rw [hb, mul_zero]

/-! ## 6. Order Lemmas -/

theorem le_refl (a : Q) : a ≤ a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [le_mk]
  dsimp only [rawLe]
  omega

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  have ⟨z, hz⟩ := Quotient.exists_rep c; subst hz
  rw [le_mk] at hab hbc ⊢
  dsimp only [rawLe] at hab hbc ⊢
  have hyd : (0 : Int) < (y.den : Int) := by have := y.den_pos; omega
  have hxd : (0 : Int) < (x.den : Int) := by have := x.den_pos; omega
  have hzd : (0 : Int) < (z.den : Int) := by have := z.den_pos; omega
  apply int_le_of_mul_le_mul_right _ hyd
  have h1 : x.num * (z.den : Int) * (y.den : Int) ≤
            y.num * (x.den : Int) * (z.den : Int) := by
    have := int_mul_le_mul_of_nonneg_right hab (by omega : (0 : Int) ≤ (z.den : Int))
    rw [Int.mul_assoc x.num, Int.mul_comm (z.den : Int) (y.den : Int), ← Int.mul_assoc]
    exact this
  have h2 : y.num * (x.den : Int) * (z.den : Int) ≤
            z.num * (x.den : Int) * (y.den : Int) := by
    have := int_mul_le_mul_of_nonneg_right hbc (by omega : (0 : Int) ≤ (x.den : Int))
    rw [Int.mul_assoc y.num, Int.mul_comm (x.den : Int) (z.den : Int), ← Int.mul_assoc]
    rw [Int.mul_assoc z.num, Int.mul_comm (x.den : Int) (y.den : Int), ← Int.mul_assoc]
    exact this
  omega

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [le_mk] at hab hba
  apply sound_raw
  dsimp only [rawEq]
  dsimp only [rawLe] at hab hba
  omega

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [le_mk, le_mk]
  dsimp only [rawLe]
  omega

theorem lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ b ≤ a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [lt_mk, le_mk, le_mk]
  dsimp only [rawLt, rawLe]
  omega

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b :=
  (lt_iff_le_not_le.mp h).1

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  rw [lt_iff_le_not_le] at hab ⊢
  exact ⟨le_trans hab.1 hbc, fun hca => hab.2 (le_trans hbc hca)⟩

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  rw [lt_iff_le_not_le] at hbc ⊢
  exact ⟨le_trans hab hbc.1, fun hca => hbc.2 (le_trans hca hab)⟩

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

theorem not_le {a b : Q} : ¬ a ≤ b ↔ b < a := by
  rw [lt_iff_le_not_le]
  constructor
  · intro h
    cases le_total a b with
    | inl hab => exact absurd hab h
    | inr hba => exact ⟨hba, h⟩
  · intro h; exact h.2

theorem not_lt {a b : Q} : ¬ a < b ↔ b ≤ a := by
  constructor
  · intro h
    cases Decidable.em (b ≤ a) with
    | inl hba => exact hba
    | inr hn => exact absurd (not_le.mp hn) h
  · intro hba hab
    exact (lt_iff_le_not_le.mp hab).2 hba

theorem ne_of_lt {a b : Q} (h : a < b) : a ≠ b := by
  intro heq
  subst heq
  exact (lt_iff_le_not_le.mp h).2 (le_refl a)

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  have ⟨z, hz⟩ := Quotient.exists_rep c; subst hz
  rw [le_mk] at h
  rw [add_mk, add_mk, le_mk]
  dsimp only [rawLe, rawAdd] at h ⊢
  rw [natCast_mul, natCast_mul, Int.add_mul, Int.add_mul]
  have h2 :
      z.num * (x.den : Int) * ((y.den : Int) * (z.den : Int)) =
      z.num * (y.den : Int) * ((x.den : Int) * (z.den : Int)) := by
    rw [Int.mul_assoc, imul_lc (x.den : Int) (y.den : Int), ← Int.mul_assoc]
  have h1 :
      x.num * (z.den : Int) * ((y.den : Int) * (z.den : Int)) ≤
      y.num * (z.den : Int) * ((x.den : Int) * (z.den : Int)) := by
    have hz : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
      int_mul_nonneg (by omega) (by omega)
    have hmul := int_mul_le_mul_of_nonneg_right h hz
    have hl :
        x.num * (z.den : Int) * ((y.den : Int) * (z.den : Int)) =
        x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc, imul_lc (z.den : Int) (y.den : Int), ← Int.mul_assoc]
    have hr :
        y.num * (z.den : Int) * ((x.den : Int) * (z.den : Int)) =
        y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) := by
      rw [Int.mul_assoc, imul_lc (z.den : Int) (x.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact hmul
  omega

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [add_comm c a, add_comm c b]
  exact add_le_add_right h c

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [lt_iff_le_not_le] at h ⊢
  refine ⟨add_le_add_right h.1 c, fun hle => h.2 ?_⟩
  have h2 := add_le_add_right hle (-c)
  rw [add_assoc, add_assoc, add_neg_cancel, add_zero, add_zero] at h2
  exact h2

theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [add_comm c a, add_comm c b]
  exact add_lt_add_right h c

theorem sub_nonneg {a b : Q} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := add_le_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-b)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1

theorem sub_pos {a b : Q} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_right h b
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-b)
    rw [add_neg_cancel, ← sub_eq_add_neg] at h1
    exact h1

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right (add_le_add_left h (-a)) (-b)
  rw [neg_add_cancel, zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [zero_eq_mk, le_mk] at ha hb
  rw [mul_mk, zero_eq_mk, le_mk]
  dsimp only [rawLe, rawMul] at ha hb ⊢
  rw [natCast_one, Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact int_mul_nonneg ha hb

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  have ⟨y, hy⟩ := Quotient.exists_rep b; subst hy
  rw [zero_eq_mk, lt_mk] at ha hb
  rw [mul_mk, zero_eq_mk, lt_mk]
  dsimp only [rawLt, rawMul] at ha hb ⊢
  rw [natCast_one, Int.zero_mul, Int.mul_one] at ha hb ⊢
  exact int_mul_pos ha hb

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  apply sub_nonneg.mp
  rw [← sub_mul]
  exact mul_nonneg (sub_nonneg.mpr hab) hc

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact mul_le_mul_of_nonneg_right hab hc

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  apply sub_pos.mp
  rw [← sub_mul]
  exact mul_pos (sub_pos.mpr hab) hc

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  rw [mul_comm c a, mul_comm c b]
  exact mul_lt_mul_of_pos_right hab hc

theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  have ⟨x, hx⟩ := Quotient.exists_rep a; subst hx
  rw [zero_eq_mk, lt_mk] at ha
  dsimp only [rawLt] at ha
  rw [natCast_one, Int.zero_mul, Int.mul_one] at ha
  rw [inv_mk, zero_eq_mk, lt_mk]
  dsimp only [rawLt, rawInv]
  split
  · dsimp only
    rw [natCast_one, Int.zero_mul, Int.mul_one]
    have := x.den_pos; omega
  · omega

theorem div_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_inv]
  exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  cases Decidable.em (b = 0) with
  | inl hb0 =>
    subst hb0
    rw [div_eq_mul_inv]
    have hinv0 : inv (0 : Q) = 0 := by
      rw [zero_eq_mk, inv_mk]
      apply sound_raw
      dsimp only [rawEq, rawInv]
      split
      · omega
      · rfl
    rw [hinv0, mul_zero]
    exact le_refl 0
  | inr hb0 =>
    have hbpos : 0 < b := not_le.mp (fun hle => hb0 (le_antisymm hle hb))
    rw [div_eq_mul_inv]
    exact mul_nonneg ha (le_of_lt (inv_pos hbpos))

theorem le_div_iff {a b c : Q} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcne : c ≠ 0 := (ne_of_lt hc).symm
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [mul_div_cancel hcne] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hcne, mul_one, ← div_eq_mul_inv] at h1
    exact h1

theorem div_le_iff {a b c : Q} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hcne : c ≠ 0 := (ne_of_lt hc).symm
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [mul_div_cancel hcne] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [mul_assoc, mul_inv_cancel hcne, mul_one, ← div_eq_mul_inv] at h1
    exact h1

theorem sq_nonneg (a : Q) : 0 ≤ a * a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn : 0 ≤ -a := by
      have := neg_le_neg h
      rw [neg_zero] at this
      exact this
    have hsq := mul_nonneg hn hn
    rw [neg_mul, mul_neg, neg_neg] at hsq
    exact hsq

theorem sq_pos_of_ne_zero {a : Q} (ha : a ≠ 0) : 0 < a * a := by
  cases le_total 0 a with
  | inl h =>
    have hpos : 0 < a := lt_iff_le_not_le.mpr ⟨h, fun hle => ha (le_antisymm hle h)⟩
    exact mul_pos hpos hpos
  | inr h =>
    have hneg : a < 0 := lt_iff_le_not_le.mpr ⟨h, fun hle => ha (le_antisymm h hle)⟩
    have hn : 0 < -a := by
      have := sub_pos.mpr hneg
      rw [sub_eq_add_neg, zero_add] at this
      exact this
    have hsq := mul_pos hn hn
    rw [neg_mul, mul_neg, neg_neg] at hsq
    exact hsq

theorem zero_lt_one : (0 : Q) < 1 := by
  rw [zero_eq_mk, one_eq_mk, lt_mk]
  dsimp only [rawLt]
  omega

theorem zero_le_one : (0 : Q) ≤ 1 := le_of_lt zero_lt_one

/-! ## 7. `ofNat`, `min`, `max`, and Auxiliary Arithmetic Lemmas -/

theorem ofNat_zero : ofNat 0 = 0 := rfl

theorem ofNat_one : ofNat 1 = 1 := rfl

theorem ofNat_add (m n : Nat) : ofNat (m + n) = ofNat m + ofNat n := by
  rw [ofNat_eq_mk, ofNat_eq_mk, ofNat_eq_mk, add_mk]
  apply sound_raw
  dsimp only [rawEq, rawAdd]
  simp only [Nat.mul_one, natCast_one, Int.mul_one, natCast_add]

theorem ofNat_mul (m n : Nat) : ofNat (m * n) = ofNat m * ofNat n := by
  rw [ofNat_eq_mk, ofNat_eq_mk, ofNat_eq_mk, mul_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul]
  rw [Nat.mul_one, natCast_one, Int.mul_one, Int.mul_one, natCast_mul]

theorem ofNat_le_ofNat {m n : Nat} : ofNat m ≤ ofNat n ↔ m ≤ n := by
  rw [ofNat_eq_mk, ofNat_eq_mk, le_mk]
  dsimp only [rawLe]
  rw [natCast_one, Int.mul_one, Int.mul_one]
  omega

theorem ofNat_lt_ofNat {m n : Nat} : ofNat m < ofNat n ↔ m < n := by
  rw [ofNat_eq_mk, ofNat_eq_mk, lt_mk]
  dsimp only [rawLt]
  rw [natCast_one, Int.mul_one, Int.mul_one]
  omega

theorem ofNat_inj {m n : Nat} : ofNat m = ofNat n ↔ m = n := by
  constructor
  · intro h
    rw [ofNat_eq_mk, ofNat_eq_mk] at h
    have hraw := exact_raw h
    dsimp only [rawEq] at hraw
    rw [natCast_one, Int.mul_one, Int.mul_one] at hraw
    omega
  · intro h; subst h; rfl

theorem ofNat_nonneg (n : Nat) : (0 : Q) ≤ ofNat n :=
  ofNat_le_ofNat.mpr (Nat.zero_le n)

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < ofNat n :=
  ofNat_lt_ofNat.mpr hn

theorem ofNat_sub {m n : Nat} (h : n ≤ m) : ofNat (m - n) = ofNat m - ofNat n := by
  have h1 : ofNat (m - n) + ofNat n = ofNat m := by
    rw [← ofNat_add, Nat.sub_add_cancel h]
  have h2 := congrArg (· + (-ofNat n)) h1
  rw [add_assoc, add_neg_cancel, add_zero, ← sub_eq_add_neg] at h2
  exact h2

theorem min_le_left (a b : Q) : min a b ≤ a := by
  unfold min
  split
  · exact le_refl a
  · next h => exact le_of_lt (not_le.mp h)

theorem min_le_right (a b : Q) : min a b ≤ b := by
  unfold min
  split
  · next h => exact h
  · exact le_refl b

theorem le_min {a b c : Q} (ha : c ≤ a) (hb : c ≤ b) : c ≤ min a b := by
  unfold min
  split
  · exact ha
  · exact hb

theorem min_eq_left_or_right (a b : Q) : min a b = a ∨ min a b = b := by
  unfold min
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem le_max_left (a b : Q) : a ≤ max a b := by
  unfold max
  split
  · next h => exact h
  · exact le_refl a

theorem le_max_right (a b : Q) : b ≤ max a b := by
  unfold max
  split
  · exact le_refl b
  · next h => exact le_of_lt (not_le.mp h)

theorem max_le {a b c : Q} (ha : a ≤ c) (hb : b ≤ c) : max a b ≤ c := by
  unfold max
  split
  · exact hb
  · exact ha

theorem add_sub_cancel (a b : Q) : a + b - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : Q) : a - b + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem mk_eq_div (num : Int) (den : Nat) (h : 0 < den) :
    mk num den h = ofInt num / ofNat den := by
  rw [div_eq_mul_inv, mk_eq_mk, ofInt_eq_mk, ofNat_eq_mk, inv_mk, mul_mk]
  apply sound_raw
  dsimp only [rawEq, rawMul, rawInv]
  split
  · dsimp only
    have habs : (den : Int).natAbs = den := by omega
    rw [habs, natCast_one, Int.mul_one, Nat.one_mul]
  · omega

end Q
end Kriesell
