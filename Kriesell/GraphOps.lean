/-
  Kriesell/GraphOps.lean
  Core multigraph primitives, walk & tree extraction, and packing-preserving
  graph reductions for Kriesell Lean Claim A.

  Pure Lean 4 core (`import Kriesell.Pilot` only): zero Mathlib imports,
  zero `sorry`, zero custom axioms, zero `native_decide`.
-/

import Kriesell.Pilot

namespace Kriesell

open KriesellPilot

/-! ## 1. Elementary `List`, `Fin`, `NoDup`, `setCard`, `cutSize`, and Degree Lemmas -/

theorem length_finRange (n : Nat) : (List.finRange n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.length_cons, List.length_map, ih]

theorem mem_finRange {n : Nat} (x : Fin n) : x ∈ List.finRange n := by
  induction n with
  | zero => exact absurd x.isLt (Nat.not_lt_zero _)
  | succ n ih =>
    rw [List.finRange_succ]
    cases x using Fin.cases with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail _ (List.mem_map_of_mem (ih i))

theorem noDup_map_of_inj {α : Type u} {β : Type v} {f : α → β}
    (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, NoDup l → NoDup (l.map f)
  | [], .nil => .nil
  | _ :: _, .cons hnot hnd =>
    .cons (fun hmem => by
      have ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
      exact hnot (hinj _ _ hfy ▸ hy))
      (noDup_map_of_inj hinj hnd)

theorem noDup_finRange (n : Nat) : NoDup (List.finRange n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.finRange_succ]
    refine .cons ?_ (noDup_map_of_inj (fun _ _ h => Fin.succ_inj.mp h) ih)
    intro hmem
    have ⟨y, _, hy⟩ := List.mem_map.mp hmem
    exact Fin.succ_ne_zero y hy

theorem noDup_filter {α : Type u} (p : α → Bool) :
    ∀ {l : List α}, NoDup l → NoDup (l.filter p)
  | [], .nil => .nil
  | a :: l, .cons hnot hnd => by
    have ih := noDup_filter p hnd
    cases hp : p a
    · simpa [hp] using ih
    · simp only [List.filter_cons, hp]
      refine .cons ?_ ih
      intro hmem
      exact hnot (List.mem_filter.mp hmem).1

theorem getElem_inj_of_noDup {α : Type u} :
    ∀ {l : List α}, NoDup l →
      ∀ {i j : Fin l.length}, l[i.val]'i.isLt = l[j.val]'j.isLt → i = j
  | [], _, i, _, _ => absurd i.isLt (Nat.not_lt_zero _)
  | a :: l, .cons hnot hnd, i, j, heq => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ] at heq
        have hmem : l[j'.val]'j'.isLt ∈ l := getElem_mem_list l j'.val j'.isLt
        exact hnot (heq ▸ hmem)
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        exfalso
        simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ] at heq
        have hmem : l[i'.val]'i'.isLt ∈ l := getElem_mem_list l i'.val i'.isLt
        exact hnot (heq.symm ▸ hmem)
      | succ j' =>
        have hsub : i' = j' := getElem_inj_of_noDup hnd heq
        exact congrArg Fin.succ hsub

theorem exists_fin_getElem_of_mem {α : Type u} :
    ∀ {l : List α} {a : α}, a ∈ l → ∃ i : Fin l.length, l[i.val]'i.isLt = a
  | [], _, h => absurd h (by simp)
  | _ :: l, a, h => by
    cases h with
    | head => exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
    | tail _ h' =>
      have ⟨i, hi⟩ := exists_fin_getElem_of_mem h'
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

/-- Constructive index finder in a list given a membership proof. -/
def findFin {α : Type u} [DecidableEq α] :
    (l : List α) → (x : α) → x ∈ l → Fin l.length
  | [], _, h => absurd h (by simp)
  | a :: l, x, h =>
    if hax : a = x then
      ⟨0, Nat.zero_lt_succ _⟩
    else
      have hx : x ∈ l := by
        cases h with
        | head => exact absurd rfl hax
        | tail _ h' => exact h'
      let i := findFin l x hx
      ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem getElem_findFin {α : Type u} [DecidableEq α] :
    ∀ (l : List α) (x : α) (h : x ∈ l), l[(findFin l x h).val]'(findFin l x h).isLt = x
  | [], _, h => absurd h (by simp)
  | a :: l, x, h => by
    unfold findFin
    split
    · next hax => exact hax
    · next hax => exact getElem_findFin l x _

theorem findFin_getElem_of_noDup {α : Type u} [DecidableEq α]
    {l : List α} (hnd : NoDup l) (i : Fin l.length) (h : l[i.val]'i.isLt ∈ l) :
    findFin l (l[i.val]'i.isLt) h = i :=
  getElem_inj_of_noDup hnd (getElem_findFin l (l[i.val]'i.isLt) h)

theorem noDup_of_map {α : Type u} {β : Type v} (f : α → β) :
    ∀ {l : List α}, NoDup (l.map f) → NoDup l
  | [], _ => .nil
  | _ :: _, .cons hnot hnd =>
    .cons (fun hmem => hnot (List.mem_map_of_mem hmem)) (noDup_of_map f hnd)

theorem countP_congr {α : Type u} {p q : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.countP p = l.countP q
  | [], _ => rfl
  | a :: l, h => by
    rw [countP_cons_b2n, countP_cons_b2n, h a (List.Mem.head _),
        countP_congr l (fun b hb => h b (List.Mem.tail _ hb))]

theorem countP_eq_zero_of_false {α : Type u} (p : α → Bool)
    (h : ∀ a, p a = false) : ∀ l : List α, l.countP p = 0
  | [] => rfl
  | a :: l => by
    rw [countP_cons_b2n, h a, countP_eq_zero_of_false p h l]
    rfl

theorem countP_eq_length_of_true {α : Type u} (p : α → Bool)
    (h : ∀ a, p a = true) : ∀ l : List α, l.countP p = l.length
  | [] => rfl
  | a :: l => by
    rw [countP_cons_b2n, h a, countP_eq_length_of_true p h l, List.length_cons]
    simp [b2n]; omega

theorem countP_add_compl {α : Type u} (p : α → Bool) :
    ∀ l : List α, l.countP p + l.countP (fun a => !p a) = l.length
  | [] => rfl
  | a :: l => by
    have ih := countP_add_compl p l
    rw [countP_cons_b2n, countP_cons_b2n, List.length_cons]
    unfold b2n
    cases p a <;> simp <;> omega

theorem countP_le_length {α : Type u} (p : α → Bool) (l : List α) :
    l.countP p ≤ l.length := by
  have := countP_add_compl p l
  omega

theorem countP_le_of_imp {α : Type u} (p q : α → Bool)
    (himp : ∀ a, p a = true → q a = true) :
    ∀ l : List α, l.countP p ≤ l.countP q
  | [] => Nat.le_refl 0
  | a :: l => by
    have ih := countP_le_of_imp p q himp l
    rw [countP_cons_b2n, countP_cons_b2n]
    unfold b2n
    cases hp : p a
    · cases q a <;> simp <;> omega
    · rw [himp a hp]; simp; omega

theorem countP_lt_of_imp_strict {α : Type u} (p q : α → Bool)
    (himp : ∀ a, p a = true → q a = true) :
    ∀ {l : List α}, (∃ a ∈ l, q a = true ∧ p a = false) → l.countP p < l.countP q
  | [], ⟨_, h, _, _⟩ => absurd h (by simp)
  | a :: l, ⟨b, hb, hqb, hpb⟩ => by
    rw [countP_cons_b2n, countP_cons_b2n]
    cases hb with
    | head =>
      have hle := countP_le_of_imp p q himp l
      rw [hpb, hqb]
      unfold b2n; simp; omega
    | tail _ hb' =>
      have ih := countP_lt_of_imp_strict p q himp ⟨b, hb', hqb, hpb⟩
      unfold b2n
      cases hp : p a
      · cases q a <;> simp <;> omega
      · rw [himp a hp]; simp; omega

theorem countP_pos_iff {α : Type u} (p : α → Bool) :
    ∀ l : List α, 0 < l.countP p ↔ ∃ a ∈ l, p a = true
  | [] => by simp
  | a :: l => by
    have ih := countP_pos_iff p l
    rw [countP_cons_b2n]
    unfold b2n
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]
      constructor
      · intro ⟨b, hb, hpb⟩; exact ⟨b, List.Mem.tail _ hb, hpb⟩
      · intro ⟨b, hb, hpb⟩
        cases hb with
        | head => rw [hp] at hpb; cases hpb
        | tail _ hb' => exact ⟨b, hb', hpb⟩
    · simp only [↓reduceIte]
      exact ⟨fun _ => ⟨a, List.Mem.head _, hp⟩, fun _ => by omega⟩

theorem countP_add_diff {α : Type u} (p q : α → Bool) :
    ∀ l : List α, l.countP p = l.countP (fun a => p a && q a) + l.countP (fun a => p a && !q a)
  | [] => rfl
  | a :: l => by
    have ih := countP_add_diff p q l
    rw [countP_cons_b2n, countP_cons_b2n, countP_cons_b2n]
    unfold b2n
    cases p a <;> cases q a <;> simp <;> omega

theorem countP_filter_and {α : Type u} (p q : α → Bool) :
    ∀ l : List α, (l.filter q).countP p = l.countP (fun a => q a && p a)
  | [] => rfl
  | a :: l => by
    have ih := countP_filter_and p q l
    cases hq : q a
    · simp [hq, ih]
    · simp [hq, countP_cons_b2n, ih]

theorem countP_beq_of_noDup {α : Type u} [BEq α] [LawfulBEq α] :
    ∀ {l : List α} (a : α), NoDup l → a ∈ l → l.countP (fun x => x == a) = 1
  | [], _, _, h => absurd h (by simp)
  | b :: l, a, .cons hnot hnd, hmem => by
    rw [countP_cons_b2n]
    cases hmem with
    | head =>
      have hzero : l.countP (fun x => x == b) = 0 := by
        have hfalse : ∀ x ∈ l, (x == b) = false := by
          intro x hx
          cases hxb : (x == b)
          · rfl
          · exact absurd (beq_iff_eq.mp hxb ▸ hx) hnot
        rw [countP_congr l hfalse, countP_eq_zero_of_false (fun _ => false) (fun _ => rfl) l]
      rw [beq_self_eq_true, hzero]; rfl
    | tail _ hmem' =>
      have hne : (b == a) = false := by
        cases hba : (b == a)
        · rfl
        · exact absurd (beq_iff_eq.mp hba ▸ hmem') hnot
      rw [hne, countP_beq_of_noDup a hnd hmem']; rfl

theorem countP_finRange_beq {n : Nat} (v : Fin n) :
    (List.finRange n).countP (fun x => x == v) = 1 :=
  countP_beq_of_noDup v (noDup_finRange n) (mem_finRange v)

theorem countP_finRange_ne {n : Nat} (v : Fin n) :
    (List.finRange n).countP (fun x => x != v) = n - 1 := by
  have h1 := countP_add_compl (fun x : Fin n => x == v) (List.finRange n)
  have h2 := countP_finRange_beq v
  have h3 := length_finRange n
  have hcongr : (List.finRange n).countP (fun x => !(x == v)) =
      (List.finRange n).countP (fun x => x != v) := by
    apply countP_congr; intro x _; rfl
  omega

theorem countP_remove_one {α : Type u} [BEq α] [LawfulBEq α]
    (p : α → Bool) {l : List α} (hnd : NoDup l) {a : α} (ha : a ∈ l) :
    l.countP (fun x => (x != a) && p x) + b2n (p a) = l.countP p := by
  induction l with
  | nil => exact absurd ha (by simp)
  | cons b l ih =>
    cases hnd with
    | cons hnot hnd' =>
      rw [countP_cons_b2n, countP_cons_b2n]
      cases ha with
      | head =>
        have hcongr : l.countP (fun x => (x != a) && p x) = l.countP p := by
          apply countP_congr
          intro x hx
          have hxa : (x != a) = true := by
            cases h : (x == a)
            · simp [bne, h]
            · exact absurd (beq_iff_eq.mp h ▸ hx) hnot
          simp [hxa]
        rw [hcongr]
        have haa : (a != a) = false := by simp
        rw [haa]; unfold b2n; simp; omega
      | tail _ ha' =>
        have hba : (b != a) = true := by
          cases h : (b == a)
          · simp [bne, h]
          · exact absurd (beq_iff_eq.mp h ▸ ha') hnot
        rw [hba]
        have := ih hnd' ha'
        simp; omega

theorem countP_remove_two {α : Type u} [BEq α] [LawfulBEq α]
    (p : α → Bool) {l : List α} (hnd : NoDup l) {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    l.countP (fun x => ((x != a) && (x != b)) && p x) + b2n (p a) + b2n (p b) = l.countP p := by
  have h1 := countP_remove_one p hnd ha
  have h2 := countP_remove_one (fun x => (x != a) && p x) hnd hb
  have hba : (b != a) = true := by
    cases h : (b == a)
    · simp [bne, h]
    · exact absurd (beq_iff_eq.mp h).symm hne
  have hcongr : l.countP (fun x => (x != b) && ((x != a) && p x)) =
      l.countP (fun x => ((x != a) && (x != b)) && p x) := by
    apply countP_congr
    intro x _
    cases (x != a) <;> cases (x != b) <;> cases p x <;> rfl
  rw [hcongr, hba, Bool.true_and] at h2
  omega

/-! ### `cutSize` and `IsTerminalCut` Lemmas -/

theorem isLink_symm {n m : Nat} {G : Multigraph n m} {e : Fin m} {x y : Fin n}
    (h : G.isLink e x y) : G.isLink e y x := by
  cases h with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

theorem isLink_self {n m : Nat} (G : Multigraph n m) (e : Fin m) :
    G.isLink e (G.u e) (G.v e) :=
  Or.inl ⟨rfl, rfl⟩

theorem isLink_eq_pairs {n m : Nat} {G : Multigraph n m} {e : Fin m} {a b x y : Fin n}
    (h1 : G.isLink e a b) (h2 : G.isLink e x y) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  rcases h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;> rcases h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
  · exact Or.inl ⟨hu1.symm.trans hu2, hv1.symm.trans hv2⟩
  · exact Or.inr ⟨hu1.symm.trans hu2, hv1.symm.trans hv2⟩
  · exact Or.inr ⟨hv1.symm.trans hv2, hu1.symm.trans hu2⟩
  · exact Or.inl ⟨hv1.symm.trans hv2, hu1.symm.trans hu2⟩

theorem bne_eq_true_of_ne {α : Type u} [BEq α] [LawfulBEq α] {a b : α} (h : a ≠ b) :
    (a != b) = true := by
  cases hab : (a == b)
  · simp [bne, hab]
  · exact absurd (beq_iff_eq.mp hab) h

theorem crosses_compl {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) (e : Fin m) :
    G.crosses (setCompl X) e = G.crosses X e := by
  unfold Multigraph.crosses setCompl
  cases X (G.u e) <;> cases X (G.v e) <;> rfl

theorem crosses_of_isLink {n m : Nat} {G : Multigraph n m} {X : Fin n → Bool}
    {e : Fin m} {x y : Fin n} (h : G.isLink e x y) :
    G.crosses X e = (X x != X y) := by
  unfold Multigraph.crosses
  cases h with
  | inl h => rw [h.1, h.2]
  | inr h =>
    rw [h.1, h.2]
    cases X x <;> cases X y <;> rfl

theorem cutSize_congr {n m : Nat} (G : Multigraph n m) {X Y : Fin n → Bool}
    (h : ∀ x, X x = Y x) : G.cutSize X = G.cutSize Y := by
  unfold Multigraph.cutSize Multigraph.crosses
  apply countP_congr
  intro e _
  rw [h (G.u e), h (G.v e)]

theorem cutSize_compl {n m : Nat} (G : Multigraph n m) (X : Fin n → Bool) :
    G.cutSize (setCompl X) = G.cutSize X := by
  unfold Multigraph.cutSize
  apply countP_congr
  intro e _
  exact crosses_compl G X e

theorem cutSize_eq_zero_of_const {n m : Nat} (G : Multigraph n m) (b : Bool) :
    G.cutSize (fun _ => b) = 0 := by
  unfold Multigraph.cutSize Multigraph.crosses
  apply countP_eq_zero_of_false
  intro e
  cases b <;> rfl

theorem isTerminalCut_compl {n : Nat} (S X : Fin n → Bool) :
    IsTerminalCut S (setCompl X) ↔ IsTerminalCut S X := by
  constructor
  · intro ⟨⟨s, hs, hXs⟩, ⟨t, ht, hXt⟩⟩
    unfold setCompl at hXs hXt
    refine ⟨⟨t, ht, ?_⟩, ⟨s, hs, ?_⟩⟩
    · cases h : X t <;> simp_all
    · cases h : X s <;> simp_all
  · intro ⟨⟨s, hs, hXs⟩, ⟨t, ht, hXt⟩⟩
    exact ⟨⟨t, ht, by simp [setCompl, hXt]⟩, ⟨s, hs, by simp [setCompl, hXs]⟩⟩

theorem cutSize_zero_terminals_side {n m : Nat} {G : Multigraph n m} {S U : Fin n → Bool} {L : Nat}
    (hL : 1 ≤ L) (hconn : TermEdgeConnAtLeast G S L) (hzero : G.cutSize U = 0) :
    (∀ s, S s = true → U s = true) ∨ (∀ s, S s = true → U s = false) := by
  cases Classical.em (∃ s, S s = true ∧ U s = true) with
  | inl h1 =>
    left
    intro t ht
    cases hUt : U t with
    | true => rfl
    | false =>
      have hge := hconn U ⟨h1, ⟨t, ht, hUt⟩⟩
      omega
  | inr h1 =>
    right
    intro s hs
    cases hUs : U s with
    | false => rfl
    | true => exact absurd ⟨s, hs, hUs⟩ h1

/-! ### `setCard` Definition and Lemmas -/

/-- Cardinality of a Boolean vertex subset `A : Fin n → Bool`. -/
def setCard {n : Nat} (A : Fin n → Bool) : Nat :=
  (List.finRange n).countP A

theorem setCard_congr {n : Nat} {A B : Fin n → Bool} (h : ∀ x, A x = B x) :
    setCard A = setCard B :=
  countP_congr (List.finRange n) (fun x _ => h x)

theorem setCard_compl {n : Nat} (A : Fin n → Bool) :
    setCard A + setCard (setCompl A) = n := by
  unfold setCard setCompl
  rw [countP_add_compl A (List.finRange n), length_finRange]

theorem setCard_le_n {n : Nat} (A : Fin n → Bool) : setCard A ≤ n := by
  have := setCard_compl A; omega

theorem setCard_pos_iff {n : Nat} (A : Fin n → Bool) :
    0 < setCard A ↔ NonemptySet A := by
  unfold setCard NonemptySet
  rw [countP_pos_iff]
  constructor
  · intro ⟨x, _, hx⟩; exact ⟨x, hx⟩
  · intro ⟨x, hx⟩; exact ⟨x, mem_finRange x, hx⟩

theorem setCard_eq_zero_iff {n : Nat} (A : Fin n → Bool) :
    setCard A = 0 ↔ ∀ x : Fin n, A x = false := by
  constructor
  · intro h x
    cases hAx : A x
    · rfl
    · have hpos : 0 < setCard A := (setCard_pos_iff A).mpr ⟨x, hAx⟩
      omega
  · intro h
    exact countP_eq_zero_of_false A h (List.finRange n)

theorem setCard_singleton {n : Nat} (v : Fin n) :
    setCard (fun x : Fin n => x == v) = 1 :=
  countP_finRange_beq v

theorem setCard_all (n : Nat) : setCard (fun _ : Fin n => true) = n := by
  unfold setCard
  rw [countP_eq_length_of_true _ (fun _ => rfl), length_finRange]

theorem setCard_empty (n : Nat) : setCard (fun _ : Fin n => false) = 0 :=
  countP_eq_zero_of_false _ (fun _ => rfl) (List.finRange n)

theorem setCard_le {n : Nat} {A B : Fin n → Bool}
    (h : ∀ x, A x = true → B x = true) : setCard A ≤ setCard B :=
  countP_le_of_imp A B h (List.finRange n)

theorem setCard_lt {n : Nat} {A B : Fin n → Bool}
    (h : ∀ x, A x = true → B x = true) (hstrict : ∃ x, B x = true ∧ A x = false) :
    setCard A < setCard B := by
  have ⟨x, hBx, hAx⟩ := hstrict
  exact countP_lt_of_imp_strict A B h ⟨x, mem_finRange x, hBx, hAx⟩

theorem setCard_add_diff {n : Nat} (A B : Fin n → Bool) :
    setCard A = setCard (setInter A B) + setCard (setDiff A B) :=
  countP_add_diff A B (List.finRange n)

theorem setCard_ge_two_iff {n : Nat} (A : Fin n → Bool) :
    2 ≤ setCard A ↔ ∃ x y : Fin n, x ≠ y ∧ A x = true ∧ A y = true := by
  constructor
  · intro hge
    have hpos : 0 < setCard A := by omega
    have ⟨x, hAx⟩ := (setCard_pos_iff A).mp hpos
    have hrem := countP_remove_one A (noDup_finRange n) (mem_finRange x)
    rw [hAx] at hrem
    change (List.finRange n).countP (fun z => (z != x) && A z) + 1 = setCard A at hrem
    have hpos' : 0 < (List.finRange n).countP (fun z => (z != x) && A z) := by omega
    have ⟨y, _, hy⟩ := (countP_pos_iff (fun z => (z != x) && A z) (List.finRange n)).mp hpos'
    have ⟨hne, hAy⟩ := Bool.and_eq_true_iff.mp hy
    refine ⟨x, y, ?_, hAx, hAy⟩
    intro heq
    subst heq
    simp at hne
  · intro ⟨x, y, hne, hAx, hAy⟩
    have hrem := countP_remove_one A (noDup_finRange n) (mem_finRange x)
    rw [hAx] at hrem
    change (List.finRange n).countP (fun z => (z != x) && A z) + 1 = setCard A at hrem
    have hyx : (y != x) = true := by
      cases h : (y == x)
      · simp [bne, h]
      · exact absurd (beq_iff_eq.mp h).symm hne
    have hpos' : 0 < (List.finRange n).countP (fun z => (z != x) && A z) :=
      (countP_pos_iff _ _).mpr ⟨y, mem_finRange y, by simp [hyx, hAy]⟩
    omega

/-! ### Incidence, Degree, and `otherEndpoint` -/

/-- Edge `e` is incident to vertex `v`. -/
def isIncident {n m : Nat} (G : Multigraph n m) (v : Fin n) (e : Fin m) : Bool :=
  (G.u e == v) || (G.v e == v)

/-- Cut-degree of vertex `v` (`|δ_G({v})|`, excludes loops at `v`). -/
def cutDeg {n m : Nat} (G : Multigraph n m) (v : Fin n) : Nat :=
  G.cutSize (fun x => x == v)

/-- Number of edges incident to `v` (counts each loop at `v` once). -/
def incDeg {n m : Nat} (G : Multigraph n m) (v : Fin n) : Nat :=
  (List.finRange m).countP (isIncident G v)

/-- The endpoint of edge `e` opposite to `v` (meaningful when `e` is incident to `v`). -/
def otherEndpoint {n m : Nat} (G : Multigraph n m) (v : Fin n) (e : Fin m) : Fin n :=
  if G.u e == v then G.v e else G.u e

theorem isLink_otherEndpoint {n m : Nat} {G : Multigraph n m} {v : Fin n} {e : Fin m}
    (hinc : isIncident G v e = true) :
    G.isLink e v (otherEndpoint G v e) := by
  unfold isIncident at hinc
  unfold otherEndpoint
  cases hu : (G.u e == v)
  · simp only [hu, Bool.false_or] at hinc
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Or.inr ⟨rfl, beq_iff_eq.mp hinc⟩
  · simp only [↓reduceIte]
    exact Or.inl ⟨beq_iff_eq.mp hu, rfl⟩

theorem otherEndpoint_ne_of_loopless {n m : Nat} {G : Multigraph n m} {v : Fin n} {e : Fin m}
    (hloop : G.isLoop e = false) (hinc : isIncident G v e = true) :
    otherEndpoint G v e ≠ v := by
  have hlink := isLink_otherEndpoint hinc
  intro heq
  rw [heq] at hlink
  unfold Multigraph.isLoop at hloop
  cases hlink with
  | inl h => rw [h.1, h.2, beq_self_eq_true] at hloop; cases hloop
  | inr h => rw [h.1, h.2, beq_self_eq_true] at hloop; cases hloop

theorem crosses_singleton_of_loopless {n m : Nat} {G : Multigraph n m} {v : Fin n} {e : Fin m}
    (hloop : G.isLoop e = false) :
    G.crosses (fun x => x == v) e = isIncident G v e := by
  unfold Multigraph.crosses isIncident
  unfold Multigraph.isLoop at hloop
  dsimp only
  cases hu : (G.u e == v)
  · cases hv : (G.v e == v) <;> rfl
  · cases hv : (G.v e == v)
    · rfl
    · have h1 : G.u e = v := beq_iff_eq.mp hu
      have h2 : G.v e = v := beq_iff_eq.mp hv
      rw [h1, h2, beq_self_eq_true] at hloop
      cases hloop

theorem crosses_singleton_true_iff {n m : Nat} (G : Multigraph n m) (v : Fin n) (e : Fin m) :
    G.crosses (fun x => x == v) e = true ↔ isIncident G v e = true ∧ G.isLoop e = false := by
  cases hloop : G.isLoop e
  · rw [crosses_singleton_of_loopless hloop]
    simp
  · rw [loop_not_crosses G _ e hloop]
    simp

theorem cutDeg_eq_incDeg_of_loopless {n m : Nat} {G : Multigraph n m}
    (hloopless : ∀ e : Fin m, G.isLoop e = false) (v : Fin n) :
    cutDeg G v = incDeg G v := by
  unfold cutDeg incDeg Multigraph.cutSize
  apply countP_congr
  intro e _
  exact crosses_singleton_of_loopless (hloopless e)

/-- List of all distinct edge IDs incident to vertex `v`. -/
def incidentEdges {n m : Nat} (G : Multigraph n m) (v : Fin n) : List (Fin m) :=
  (List.finRange m).filter (isIncident G v)

theorem incidentEdges_length {n m : Nat} (G : Multigraph n m) (v : Fin n) :
    (incidentEdges G v).length = incDeg G v :=
  length_filter_eq_countP (isIncident G v) (List.finRange m)

theorem noDup_incidentEdges {n m : Nat} (G : Multigraph n m) (v : Fin n) :
    NoDup (incidentEdges G v) :=
  noDup_filter (isIncident G v) (noDup_finRange m)

theorem mem_incidentEdges_iff {n m : Nat} (G : Multigraph n m) (v : Fin n) (e : Fin m) :
    e ∈ incidentEdges G v ↔ isIncident G v e = true := by
  unfold incidentEdges
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_finRange e, h⟩⟩

/-! ## 2. Walk Operations, Simple Walks, `extractTree`, and Packing Constructors -/

end Kriesell

namespace KriesellPilot

open Kriesell

/-- Concatenate two walks. -/
def Walk.append {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y z : Fin n} :
    Walk H x y → Walk H y z → Walk H x z
  | .nil _, w2 => w2
  | .cons e he hlink rest, w2 => .cons e he hlink (rest.append w2)

theorem Walk.edgeList_append {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y z : Fin n}
    (w1 : Walk H x y) (w2 : Walk H y z) :
    (w1.append w2).edgeList = w1.edgeList ++ w2.edgeList := by
  induction w1 with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [Walk.append, Walk.edgeList, ih]

theorem Walk.start_mem {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    Walk H x y → H.verts x = true
  | .nil hx => hx
  | .cons e he hlink _ => by
    cases hlink with
    | inl h => exact h.1 ▸ H.u_mem e he
    | inr h => exact h.2 ▸ H.v_mem e he

theorem Walk.end_mem {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    Walk H x y → H.verts y = true
  | .nil hx => hx
  | .cons _ _ _ rest => rest.end_mem

/-- Reverse a walk. -/
def Walk.reverse {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    Walk H x y → Walk H y x
  | .nil hx => .nil hx
  | .cons e he hlink rest =>
    rest.reverse.append (.cons e he (isLink_symm hlink) (.nil (Walk.start_mem (.cons e he hlink rest))))

theorem Walk.edgeList_reverse {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n}
    (w : Walk H x y) :
    w.reverse.edgeList = w.edgeList.reverse := by
  induction w with
  | nil _ => rfl
  | cons e he hlink rest ih =>
    simp [Walk.reverse, Walk.edgeList_append, Walk.edgeList, ih]

/-- Lift a walk along subgraph inclusion. -/
def Walk.of_le {n m : Nat} {G : Multigraph n m} {H1 H2 : Subgraph G}
    (hV : ∀ x, H1.verts x = true → H2.verts x = true)
    (hE : ∀ e, H1.edges e = true → H2.edges e = true)
    {x y : Fin n} : Walk H1 x y → Walk H2 x y
  | .nil hx => .nil (hV _ hx)
  | .cons e he hlink rest => .cons e (hE e he) hlink (rest.of_le hV hE)

theorem Walk.edgeList_of_le {n m : Nat} {G : Multigraph n m} {H1 H2 : Subgraph G}
    (hV : ∀ x, H1.verts x = true → H2.verts x = true)
    (hE : ∀ e, H1.edges e = true → H2.edges e = true)
    {x y : Fin n} (w : Walk H1 x y) :
    (w.of_le hV hE).edgeList = w.edgeList := by
  induction w with
  | nil _ => rfl
  | cons _ _ _ _ ih => simp [Walk.of_le, Walk.edgeList, ih]

/-- Sequence of vertices visited by a walk (including both endpoints). -/
def Walk.vertList {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    Walk H x y → List (Fin n)
  | .nil (x := x) _ => [x]
  | .cons (x := x) _ _ _ rest => x :: rest.vertList

theorem Walk.start_mem_vertList {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    {x y : Fin n} (w : Walk H x y) : x ∈ w.vertList := by
  cases w <;> exact List.Mem.head _

theorem Walk.end_mem_vertList {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    {x y : Fin n} (w : Walk H x y) : y ∈ w.vertList := by
  induction w with
  | nil _ => exact List.Mem.head _
  | cons _ _ _ _ ih => exact List.Mem.tail _ ih

theorem Walk.endpoints_mem_vertList {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    {x y : Fin n} (w : Walk H x y) {e : Fin m} {a b : Fin n}
    (he : e ∈ w.edgeList) (hlink : G.isLink e a b) :
    a ∈ w.vertList ∧ b ∈ w.vertList := by
  induction w with
  | nil _ => cases he
  | @cons x' y' _ e' _ hlink' rest ih =>
    cases he with
    | head =>
      cases isLink_eq_pairs hlink hlink' with
      | inl h =>
        rcases h with ⟨rfl, rfl⟩
        exact ⟨List.Mem.head _, List.Mem.tail _ rest.start_mem_vertList⟩
      | inr h =>
        rcases h with ⟨rfl, rfl⟩
        exact ⟨List.Mem.tail _ rest.start_mem_vertList, List.Mem.head _⟩
    | tail _ he' =>
      have ⟨ha, hb⟩ := ih he'
      exact ⟨List.Mem.tail _ ha, List.Mem.tail _ hb⟩

theorem Walk.noDup_edgeList_of_noDup_vertList {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    {x y : Fin n} (w : Walk H x y) (hnd : NoDup w.vertList) : NoDup w.edgeList := by
  induction w with
  | nil _ => exact .nil
  | cons e _ hlink rest ih =>
    cases hnd with
    | cons hnot hnd' =>
      refine .cons ?_ (ih hnd')
      intro he
      exact hnot (rest.endpoints_mem_vertList he hlink).1

/-- Extract a vertex-simple suffix of `w` starting at any vertex `v ∈ w.vertList`. -/
def Walk.suffixFrom {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    (w : Walk H x y) → (v : Fin n) → v ∈ w.vertList → NoDup w.vertList →
      Σ' w' : Walk H v y, NoDup w'.vertList ∧ (∀ e, e ∈ w'.edgeList → e ∈ w.edgeList)
  | .nil hx, v, hv, hnd => by
    have hvx : v = x := by
      cases hv with
      | head => rfl
      | tail _ h => cases h
    subst hvx
    exact ⟨.nil hx, hnd, fun _ h => h⟩
  | .cons e he hlink rest, v, hv, hnd =>
    if hvx : v = x then by
      subst hvx
      exact ⟨.cons e he hlink rest, hnd, fun _ h => h⟩
    else
      have hv' : v ∈ rest.vertList := by
        cases hv with
        | head => exact absurd rfl hvx
        | tail _ h => exact h
      have hnd' : NoDup rest.vertList := by
        cases hnd with
        | cons _ h => exact h
      let ⟨w', hndw, hsub⟩ := rest.suffixFrom v hv' hnd'
      ⟨w', hndw, fun e' he' => List.Mem.tail _ (hsub e' he')⟩

/-- Convert any walk into a vertex-simple (hence edge-simple) walk using a subset of its edges. -/
def Walk.toSimple {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n} :
    (w : Walk H x y) →
      Σ' w' : Walk H x y, NoDup w'.vertList ∧ (∀ e, e ∈ w'.edgeList → e ∈ w.edgeList)
  | .nil hx => ⟨.nil hx, .cons (by simp) .nil, fun _ h => h⟩
  | .cons e he hlink rest =>
    let ⟨w', hnd', hsub'⟩ := rest.toSimple
    if hmem : x ∈ w'.vertList then
      let ⟨w'', hnd'', hsub''⟩ := w'.suffixFrom x hmem hnd'
      ⟨w'', hnd'', fun e' he' => List.Mem.tail _ (hsub' e' (hsub'' e' he'))⟩
    else
      ⟨.cons e he hlink w', .cons hmem hnd', fun e' he' => by
        cases he' with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (hsub' e' h)⟩

theorem Walk.noDupEdges {n m : Nat} {G : Multigraph n m} {H : Subgraph G} {x y : Fin n}
    (w : Walk H x y) :
    ∃ w' : Walk H x y, NoDup w'.edgeList ∧ (∀ e, e ∈ w'.edgeList → e ∈ w.edgeList) := by
  let ⟨w', hndv, hsub⟩ := w.toSimple
  exact ⟨w', w'.noDup_edgeList_of_noDup_vertList hndv, hsub⟩

/-- First-hit lemma: a walk from `¬A` to `A` has a prefix staying outside `A`
followed by an edge crossing from `¬A` to `A`. -/
theorem Walk.firstHit {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    (A : Fin n → Bool) {x y : Fin n} (w : Walk H x y)
    (hx : A x = false) (hy : A y = true) :
    ∃ (u v : Fin n) (e : Fin m) (_he : H.edges e = true) (_hlink : G.isLink e u v)
      (pref : Walk H x u),
      A u = false ∧ A v = true ∧ G.crosses A e = true ∧
      (∀ z, z ∈ pref.vertList → A z = false) ∧
      e ∈ w.edgeList ∧
      (∀ e', e' ∈ pref.edgeList → e' ∈ w.edgeList) := by
  induction w with
  | nil _ => rw [hx] at hy; cases hy
  | cons e he hlink rest ih =>
    rename_i a b c
    cases hb : A b
    · have ⟨u, v, e', he', hlink', pref, hAu, hAv, hcross, hpref, hemem, hsub⟩ := ih hb hy
      refine ⟨u, v, e', he', hlink', .cons e he hlink pref, hAu, hAv, hcross, ?_,
        List.Mem.tail _ hemem, ?_⟩
      · intro z hz
        cases hz with
        | head => exact hx
        | tail _ hz' => exact hpref z hz'
      · intro e'' he''
        cases he'' with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail _ (hsub e'' h)
    · refine ⟨a, b, e, he, hlink, .nil (Walk.start_mem (.cons e he hlink rest)),
        hx, hb, ?_, ?_, List.Mem.head _, fun _ h => by cases h⟩
      · rw [crosses_of_isLink hlink, hx, hb]; rfl
      · intro z hz
        cases hz with
        | head => exact hx
        | tail _ h => cases h

/-- Last-exit lemma: a walk from `¬A` to `A` has an edge crossing from `¬A` to `A`
followed by a suffix staying inside `A`. -/
theorem Walk.lastExit {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    (A : Fin n → Bool) {x y : Fin n} (w : Walk H x y)
    (hx : A x = false) (hy : A y = true) :
    ∃ (u v : Fin n) (e : Fin m) (_he : H.edges e = true) (_hlink : G.isLink e u v)
      (suff : Walk H v y),
      A u = false ∧ A v = true ∧ G.crosses A e = true ∧
      (∀ z, z ∈ suff.vertList → A z = true) := by
  have hrev := w.reverse.firstHit (setCompl A) (by simp [setCompl, hy]) (by simp [setCompl, hx])
  have ⟨v, u, e, he, hlink, pref, hAv', hAu', _, hpref, _, _⟩ := hrev
  have hAv : A v = true := by unfold setCompl at hAv'; cases h : A v <;> simp_all
  have hAu : A u = false := by unfold setCompl at hAu'; cases h : A u <;> simp_all
  refine ⟨u, v, e, he, isLink_symm hlink, pref.reverse, hAu, hAv, ?_, ?_⟩
  · rw [crosses_of_isLink (isLink_symm hlink), hAu, hAv]; rfl
  · -- every vertex in pref.reverse.vertList is in pref.vertList
    suffices hmem : ∀ {p q : Fin n} (r : Walk H p q),
        (∀ z, z ∈ r.vertList → A z = true) → ∀ z, z ∈ r.reverse.vertList → A z = true by
      apply hmem pref
      intro z hz
      have hcz := hpref z hz
      unfold setCompl at hcz
      cases h : A z <;> simp_all
    intro p q r hr
    have happ : ∀ {a b c : Fin n} (r1 : Walk H a b) (r2 : Walk H b c) (z : Fin n),
        z ∈ (r1.append r2).vertList → z ∈ r1.vertList ∨ z ∈ r2.vertList := by
      intro a b c r1 r2 z hz
      induction r1 with
      | nil _ => exact Or.inr hz
      | cons _ _ _ _ ih1 =>
        cases hz with
        | head => exact Or.inl (List.Mem.head _)
        | tail _ h =>
          cases ih1 r2 h with
          | inl h1 => exact Or.inl (List.Mem.tail _ h1)
          | inr h2 => exact Or.inr h2
    induction r with
    | nil _ => exact hr
    | cons e1 he1 hlink1 rest1 ih1 =>
      intro z hz
      cases happ rest1.reverse (.cons e1 he1 (isLink_symm hlink1) (.nil _)) z hz with
      | inl h1 => exact ih1 (fun w hw => hr w (List.Mem.tail _ hw)) z h1
      | inr h2 =>
        cases h2 with
        | head => exact hr _ (List.Mem.tail _ rest1.start_mem_vertList)
        | tail _ h3 =>
          cases h3 with
          | head => exact hr _ (List.Mem.head _)
          | tail _ h4 => cases h4

/-! ### Subgraph Edge Count, Cycle Edge Deletion, and `extractTree` -/

/-- Number of edges in a subgraph `H`. -/
def Subgraph.edgeCount {n m : Nat} {G : Multigraph n m} (H : Subgraph G) : Nat :=
  (List.finRange m).countP H.edges

/-- Delete a single edge `e0` from subgraph `H`, keeping all vertices. -/
def Subgraph.deleteEdge {n m : Nat} {G : Multigraph n m} (H : Subgraph G) (e0 : Fin m) :
    Subgraph G where
  verts := H.verts
  edges := fun e => (e != e0) && H.edges e
  u_mem := fun e he => H.u_mem e (Bool.and_eq_true_iff.mp he).2
  v_mem := fun e he => H.v_mem e (Bool.and_eq_true_iff.mp he).2

theorem Subgraph.edgeCount_deleteEdge_lt {n m : Nat} {G : Multigraph n m}
    (H : Subgraph G) {e0 : Fin m} (he0 : H.edges e0 = true) :
    (H.deleteEdge e0).edgeCount < H.edgeCount := by
  have hrem := countP_remove_one H.edges (noDup_finRange m) (mem_finRange e0)
  rw [he0] at hrem
  change (H.deleteEdge e0).edgeCount + 1 = H.edgeCount at hrem
  omega

/-- Lift a walk that avoids `e0` into `H.deleteEdge e0`. -/
def Walk.liftAvoid {n m : Nat} {G : Multigraph n m} {H : Subgraph G} (e0 : Fin m) {x y : Fin n} :
    (w : Walk H x y) → e0 ∉ w.edgeList → Walk (H.deleteEdge e0) x y
  | .nil hx, _ => .nil hx
  | .cons e he hlink rest, hnot =>
    have hne : (e != e0) = true := by
      cases h : (e == e0)
      · simp [bne, h]
      · exact absurd (beq_iff_eq.mp h ▸ List.Mem.head _) hnot
    .cons e (by simp [Subgraph.deleteEdge, hne, he]) hlink
      (rest.liftAvoid e0 (fun h => hnot (List.Mem.tail _ h)))

/-- Reroute any walk in `H` around `e0` using a detour in `H.deleteEdge e0` between `e0`'s endpoints. -/
def Walk.rerouteDeleteEdge {n m : Nat} {G : Multigraph n m} {H : Subgraph G}
    (e0 : Fin m) {x y : Fin n} (hlink0 : G.isLink e0 x y)
    (detour : Walk (H.deleteEdge e0) x y) {a b : Fin n} :
    Walk H a b → Walk (H.deleteEdge e0) a b
  | .nil ha => .nil ha
  | @Walk.cons _ _ _ _ a' b' _ e he hlink rest =>
    let rest' := Walk.rerouteDeleteEdge e0 hlink0 detour rest
    if hee : e = e0 then
      let hlink' : G.isLink e0 a' b' := hee ▸ hlink
      if hxy : a' = x ∧ b' = y then by
        rcases hxy with ⟨rfl, rfl⟩
        exact detour.append rest'
      else by
        have hyx : a' = y ∧ b' = x := by
          cases isLink_eq_pairs hlink' hlink0 with
          | inl h => exact absurd h hxy
          | inr h => exact h
        rcases hyx with ⟨rfl, rfl⟩
        exact detour.reverse.append rest'
    else
      have hne : (e != e0) = true := by
        cases h : (e == e0)
        · simp [bne, h]
        · exact absurd (beq_iff_eq.mp h) hee
      .cons e (by simp [Subgraph.deleteEdge, hne, he]) hlink rest'

/-- Deleting the first edge of a nonempty closed trail preserves connectivity and reduces edge count. -/
theorem Subgraph.deleteEdge_connected_of_closed_trail {n m : Nat} {G : Multigraph n m}
    (H : Subgraph G) (hconn : H.IsConnected)
    {x y : Fin n} {e0 : Fin m} {he0 : H.edges e0 = true} {hlink0 : G.isLink e0 x y}
    {rest : Walk H y x} (hnd : NoDup (Walk.cons e0 he0 hlink0 rest).edgeList) :
    (H.deleteEdge e0).IsConnected ∧ (H.deleteEdge e0).edgeCount < H.edgeCount := by
  cases hnd with
  | cons hnot _ =>
    have detour : Walk (H.deleteEdge e0) x y := (rest.liftAvoid e0 hnot).reverse
    refine ⟨⟨hconn.1, fun a b ha hb => ?_⟩, H.edgeCount_deleteEdge_lt he0⟩
    have ⟨w⟩ := hconn.2 a b ha hb
    exact ⟨Walk.rerouteDeleteEdge e0 hlink0 detour w⟩

/-- Extract an `S`-Steiner tree from any connected subgraph `H` containing `S`. -/
theorem Subgraph.extractTree {n m : Nat} {G : Multigraph n m} (S : Fin n → Bool)
    (H : Subgraph G) (hconn : H.IsConnected) (hS : ∀ s, S s = true → H.verts s = true) :
    ∃ T : Subgraph G,
      IsSteinerTree G S T ∧
      (∀ x, T.verts x = true → H.verts x = true) ∧
      (∀ e, T.edges e = true → H.edges e = true) := by
  suffices ∀ k : Nat, ∀ H : Subgraph G, H.edgeCount ≤ k →
      H.IsConnected → (∀ s, S s = true → H.verts s = true) →
      ∃ T : Subgraph G,
        IsSteinerTree G S T ∧
        (∀ x, T.verts x = true → H.verts x = true) ∧
        (∀ e, T.edges e = true → H.edges e = true) by
    exact this H.edgeCount H (Nat.le_refl _) hconn hS
  intro k
  induction k with
  | zero =>
    intro H hle hconn hS
    refine ⟨H, ⟨hconn, ?_, hS⟩, fun _ h => h, fun _ h => h⟩
    intro x w _
    cases w with
    | nil _ => rfl
    | cons e he _ _ =>
      have hpos : 0 < H.edgeCount :=
        (countP_pos_iff H.edges (List.finRange m)).mpr ⟨e, mem_finRange e, he⟩
      omega
  | succ k ih =>
    intro H hle hconn hS
    cases Classical.em H.IsAcyclic with
    | inl hacyc =>
      exact ⟨H, ⟨hconn, hacyc, hS⟩, fun _ h => h, fun _ h => h⟩
    | inr hnot =>
      have ⟨x, w, hnd, hne⟩ : ∃ (x : Fin n) (w : Walk H x x), NoDup w.edgeList ∧ w.edgeList ≠ [] := by
        apply Classical.byContradiction
        intro hcontra
        apply hnot
        intro x w hnd
        apply Classical.byContradiction
        intro hne
        exact hcontra ⟨x, w, hnd, hne⟩
      cases w with
      | nil _ => exact absurd rfl hne
      | cons e0 he0 hlink0 rest =>
        have ⟨hconn', hlt⟩ := H.deleteEdge_connected_of_closed_trail hconn hnd
        have ⟨T, htree, hTV, hTE⟩ := ih (H.deleteEdge e0) (by omega) hconn' hS
        exact ⟨T, htree, hTV, fun e he => (Bool.and_eq_true_iff.mp (hTE e he)).2⟩

end KriesellPilot

namespace Kriesell

open KriesellPilot

/-- General packing constructor from `k` pairwise edge-disjoint connected subgraphs containing `S`. -/
theorem packing_of_edgeDisjoint_connected {n m k : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (H : Fin k → Subgraph G)
    (hconn : ∀ i : Fin k, (H i).IsConnected)
    (hS : ∀ i : Fin k, ∀ s : Fin n, S s = true → (H i).verts s = true)
    (hdisj : ∀ i j : Fin k, i ≠ j → ∀ e : Fin m, (H i).edges e = true → (H j).edges e = false) :
    HasSteinerTreePacking G S k := by
  have hex : ∀ i : Fin k, ∃ T : Subgraph G,
      IsSteinerTree G S T ∧
      (∀ x, T.verts x = true → (H i).verts x = true) ∧
      (∀ e, T.edges e = true → (H i).edges e = true) :=
    fun i => (H i).extractTree S (hconn i) (hS i)
  refine ⟨fun i => Classical.choose (hex i),
    fun i => (Classical.choose_spec (hex i)).1, ?_⟩
  intro i j hij e hei
  have hHi : (H i).edges e = true := (Classical.choose_spec (hex i)).2.2 e hei
  have hHj : (H j).edges e = false := hdisj i j hij e hHi
  cases hej : (Classical.choose (hex j)).edges e
  · rfl
  · have := (Classical.choose_spec (hex j)).2.2 e hej
    rw [hHj] at this; cases this

/-- Packing constructor for `k = 2` from two edge-disjoint connected subgraphs containing `S`. -/
theorem packing2_of_edgeDisjoint_connected {n m : Nat} {G : Multigraph n m} {S : Fin n → Bool}
    (H1 H2 : Subgraph G)
    (hconn1 : H1.IsConnected) (hconn2 : H2.IsConnected)
    (hS1 : ∀ s : Fin n, S s = true → H1.verts s = true)
    (hS2 : ∀ s : Fin n, S s = true → H2.verts s = true)
    (hdisj : ∀ e : Fin m, H1.edges e = true → H2.edges e = false) :
    HasSteinerTreePacking G S 2 := by
  let H : Fin 2 → Subgraph G := fun i => if i.val == 0 then H1 else H2
  apply packing_of_edgeDisjoint_connected H
  · intro i
    match i with
    | ⟨0, _⟩ => exact hconn1
    | ⟨1, _⟩ => exact hconn2
  · intro i
    match i with
    | ⟨0, _⟩ => exact hS1
    | ⟨1, _⟩ => exact hS2
  · intro i j hij e
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hij
    | ⟨0, _⟩, ⟨1, _⟩ => exact hdisj e
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp only [H]
      simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, beq_self_eq_true]
      intro h2
      cases h1 : H1.edges e
      · rfl
      · have := hdisj e h1; rw [this] at h2; cases h2
    | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hij

/-! ## 3. General Embedding Lift & Graph Reductions -/

/-! ### 3.1 General Injective Embedding Packing Lift -/

/-- Lift a subgraph of `G'` into `G` along injective vertex and edge embeddings. -/
def liftSubgraph {n' m' n m : Nat} {G' : Multigraph n' m'} {G : Multigraph n m}
    (vMap : Fin n' → Fin n) (eMap : Fin m' → Fin m)
    (hlink : ∀ e' : Fin m', G.isLink (eMap e') (vMap (G'.u e')) (vMap (G'.v e')))
    (H' : Subgraph G') : Subgraph G where
  verts := fun x => (List.finRange n').any (fun x' => (vMap x' == x) && H'.verts x')
  edges := fun e => (List.finRange m').any (fun e' => (eMap e' == e) && H'.edges e')
  u_mem := fun e he => by
    have ⟨e', _, he'⟩ := List.any_eq_true.mp he
    have ⟨heeq, hH'⟩ := Bool.and_eq_true_iff.mp he'
    have heq : eMap e' = e := beq_iff_eq.mp heeq
    have hl := hlink e'
    rw [heq] at hl
    apply List.any_eq_true.mpr
    cases hl with
    | inl h => exact ⟨G'.u e', mem_finRange _, by simp [h.1, H'.u_mem e' hH']⟩
    | inr h => exact ⟨G'.v e', mem_finRange _, by simp [h.1, H'.v_mem e' hH']⟩
  v_mem := fun e he => by
    have ⟨e', _, he'⟩ := List.any_eq_true.mp he
    have ⟨heeq, hH'⟩ := Bool.and_eq_true_iff.mp he'
    have heq : eMap e' = e := beq_iff_eq.mp heeq
    have hl := hlink e'
    rw [heq] at hl
    apply List.any_eq_true.mpr
    cases hl with
    | inl h => exact ⟨G'.v e', mem_finRange _, by simp [h.2, H'.v_mem e' hH']⟩
    | inr h => exact ⟨G'.u e', mem_finRange _, by simp [h.2, H'.u_mem e' hH']⟩

theorem liftSubgraph_verts_iff {n' m' n m : Nat} {G' : Multigraph n' m'} {G : Multigraph n m}
    (vMap : Fin n' → Fin n) (eMap : Fin m' → Fin m)
    (hlink : ∀ e' : Fin m', G.isLink (eMap e') (vMap (G'.u e')) (vMap (G'.v e')))
    (H' : Subgraph G') (x : Fin n) :
    (liftSubgraph vMap eMap hlink H').verts x = true ↔
      ∃ x' : Fin n', vMap x' = x ∧ H'.verts x' = true := by
  unfold liftSubgraph
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨x', _, hx1, hx2⟩; exact ⟨x', hx1, hx2⟩
  · intro ⟨x', hx1, hx2⟩; exact ⟨x', mem_finRange x', hx1, hx2⟩

theorem liftSubgraph_edges_iff {n' m' n m : Nat} {G' : Multigraph n' m'} {G : Multigraph n m}
    (vMap : Fin n' → Fin n) (eMap : Fin m' → Fin m)
    (hlink : ∀ e' : Fin m', G.isLink (eMap e') (vMap (G'.u e')) (vMap (G'.v e')))
    (H' : Subgraph G') (e : Fin m) :
    (liftSubgraph vMap eMap hlink H').edges e = true ↔
      ∃ e' : Fin m', eMap e' = e ∧ H'.edges e' = true := by
  unfold liftSubgraph
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro ⟨e', _, he1, he2⟩; exact ⟨e', he1, he2⟩
  · intro ⟨e', he1, he2⟩; exact ⟨e', mem_finRange e', he1, he2⟩

/-- Map a walk in `H'` forward along an embedding into `liftSubgraph`. -/
def liftWalkEmbedding {n' m' n m : Nat} {G' : Multigraph n' m'} {G : Multigraph n m}
    (vMap : Fin n' → Fin n) (eMap : Fin m' → Fin m)
    (hlink : ∀ e' : Fin m', G.isLink (eMap e') (vMap (G'.u e')) (vMap (G'.v e')))
    {H' : Subgraph G'} {x' y' : Fin n'} :
    Walk H' x' y' → Walk (liftSubgraph vMap eMap hlink H') (vMap x') (vMap y')
  | .nil hx' =>
    .nil ((liftSubgraph_verts_iff vMap eMap hlink H' _).mpr ⟨x', rfl, hx'⟩)
  | .cons e' he' hl' rest =>
    have hle : G.isLink (eMap e') (vMap _) (vMap _) := by
      have hl := hlink e'
      cases hl' with
      | inl h => rw [h.1, h.2] at hl; exact hl
      | inr h => rw [h.1, h.2] at hl; exact isLink_symm hl
    .cons (eMap e') ((liftSubgraph_edges_iff vMap eMap hlink H' _).mpr ⟨e', rfl, he'⟩)
      hle (liftWalkEmbedding vMap eMap hlink rest)

/-- Lift any `k`-Steiner tree packing along injective vertex and edge embeddings. -/
theorem packing_lift_of_embedding {n' m' n m k : Nat}
    {G' : Multigraph n' m'} {G : Multigraph n m}
    {S' : Fin n' → Bool} {S : Fin n → Bool}
    (vMap : Fin n' → Fin n) (eMap : Fin m' → Fin m)
    (heInj : ∀ e1 e2, eMap e1 = eMap e2 → e1 = e2)
    (hlink : ∀ e' : Fin m', G.isLink (eMap e') (vMap (G'.u e')) (vMap (G'.v e')))
    (hS : ∀ s : Fin n, S s = true → ∃ s' : Fin n', vMap s' = s ∧ S' s' = true)
    (hpack : HasSteinerTreePacking G' S' k) :
    HasSteinerTreePacking G S k := by
  have ⟨T', htrees, hdisj⟩ := hpack
  apply packing_of_edgeDisjoint_connected (fun i => liftSubgraph vMap eMap hlink (T' i))
  · intro i
    have hconn := (htrees i).1
    refine ⟨?_, ?_⟩
    · have ⟨x', hx'⟩ := hconn.1
      exact ⟨vMap x', (liftSubgraph_verts_iff vMap eMap hlink (T' i) _).mpr ⟨x', rfl, hx'⟩⟩
    · intro x y hx hy
      have ⟨x', hx1, hx2⟩ := (liftSubgraph_verts_iff vMap eMap hlink (T' i) x).mp hx
      have ⟨y', hy1, hy2⟩ := (liftSubgraph_verts_iff vMap eMap hlink (T' i) y).mp hy
      have ⟨w'⟩ := hconn.2 x' y' hx2 hy2
      exact ⟨hx1 ▸ hy1 ▸ liftWalkEmbedding vMap eMap hlink w'⟩
  · intro i s hs
    have ⟨s', hs1, hs2⟩ := hS s hs
    exact (liftSubgraph_verts_iff vMap eMap hlink (T' i) s).mpr ⟨s', hs1, (htrees i).2.2 s' hs2⟩
  · intro i j hij e hei
    have ⟨e', he1, he2⟩ := (liftSubgraph_edges_iff vMap eMap hlink (T' i) e).mp hei
    cases hej : (liftSubgraph vMap eMap hlink (T' j)).edges e
    · rfl
    · have ⟨e'', he1', he2'⟩ := (liftSubgraph_edges_iff vMap eMap hlink (T' j) e).mp hej
      have heq : e' = e'' := heInj e' e'' (he1.trans he1'.symm)
      subst heq
      have hfalse := hdisj i j hij e' he2
      rw [hfalse] at he2'; cases he2'

/-! ### 3.2 Loop Deletion (`deleteLoops`) Packing Lift -/

theorem deleteLoops_edges_le {n m : Nat} (G : Multigraph n m) :
    (nonLoopIds G).length ≤ m := by
  unfold nonLoopIds
  rw [length_filter_eq_countP]
  simpa [length_finRange] using countP_le_length (fun e => !G.isLoop e) (List.finRange m)

theorem deleteLoops_edges_lt {n m : Nat} (G : Multigraph n m)
    (hloop : ∃ e : Fin m, G.isLoop e = true) :
    (nonLoopIds G).length < m := by
  have ⟨e, he⟩ := hloop
  unfold nonLoopIds
  rw [length_filter_eq_countP]
  have hlt := countP_lt_of_imp_strict (fun e => !G.isLoop e) (fun _ => true)
    (fun _ _ => rfl) ⟨e, mem_finRange e, rfl, by simp [he]⟩
  rw [countP_eq_length_of_true _ (fun _ => rfl), length_finRange] at hlt
  exact hlt

theorem deleteLoops_packing_lift {n m k : Nat} (G : Multigraph n m) (S : Fin n → Bool)
    (hpack : HasSteinerTreePacking (deleteLoops G) S k) :
    HasSteinerTreePacking G S k :=
  packing_lift_of_embedding (G' := deleteLoops G) id (fun i => (nonLoopIds G)[i.val]'i.isLt)
    (fun _ _ h => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) h)
    (fun _ => isLink_self G _)
    (fun s hs => ⟨s, rfl, hs⟩)
    hpack

/-! ### 3.3 Single-Edge Deletion (`deleteEdge`) -/

/-- Remaining edge IDs after deleting edge `e0`. -/
def remainingEdges {m : Nat} (e0 : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun e => e != e0)

/-- Multigraph obtained by deleting edge `e0`. -/
def deleteEdge {n m : Nat} (G : Multigraph n m) (e0 : Fin m) :
    Multigraph n (remainingEdges e0).length where
  u := fun i => G.u ((remainingEdges e0)[i.val]'i.isLt)
  v := fun i => G.v ((remainingEdges e0)[i.val]'i.isLt)

theorem deleteEdge_edges_eq {m : Nat} (e0 : Fin m) :
    (remainingEdges e0).length = m - 1 := by
  unfold remainingEdges
  rw [length_filter_eq_countP, countP_finRange_ne e0]

theorem deleteEdge_edges_lt {m : Nat} (e0 : Fin m) :
    (remainingEdges e0).length < m := by
  rw [deleteEdge_edges_eq]
  have := e0.isLt; omega

theorem deleteEdge_cutSize_add {n m : Nat} (G : Multigraph n m) (e0 : Fin m) (X : Fin n → Bool) :
    (deleteEdge G e0).cutSize X + b2n (G.crosses X e0) = G.cutSize X := by
  unfold Multigraph.cutSize deleteEdge Multigraph.crosses
  rw [countP_finRange_getElem (fun e => X (G.u e) != X (G.v e)) (remainingEdges e0)]
  unfold remainingEdges
  rw [countP_filter_and]
  exact countP_remove_one (G.crosses X) (noDup_finRange m) (mem_finRange e0)

theorem deleteEdge_cutSize {n m : Nat} (G : Multigraph n m) (e0 : Fin m) (X : Fin n → Bool) :
    (deleteEdge G e0).cutSize X = G.cutSize X - b2n (G.crosses X e0) := by
  have := deleteEdge_cutSize_add G e0 X; omega

theorem deleteEdge_loopless {n m : Nat} {G : Multigraph n m} (e0 : Fin m)
    (hloopless : ∀ e : Fin m, G.isLoop e = false) :
    ∀ i : Fin (remainingEdges e0).length, (deleteEdge G e0).isLoop i = false :=
  fun _ => hloopless _

theorem deleteEdge_packing_lift {n m k : Nat} (G : Multigraph n m) (e0 : Fin m) (S : Fin n → Bool)
    (hpack : HasSteinerTreePacking (deleteEdge G e0) S k) :
    HasSteinerTreePacking G S k :=
  packing_lift_of_embedding (G' := deleteEdge G e0) id (fun i => (remainingEdges e0)[i.val]'i.isLt)
    (fun _ _ h => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) h)
    (fun _ => isLink_self G _)
    (fun s hs => ⟨s, rfl, hs⟩)
    hpack

/-! ### 3.4 Induced Subgraph (`inducedSubgraph`) & Connected Component Cut Invariance -/

/-- List of vertices in subset `U`. -/
def vertsOf {n : Nat} (U : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter U

/-- List of edges with both endpoints in `U`. -/
def edgesIn {n m : Nat} (G : Multigraph n m) (U : Fin n → Bool) : List (Fin m) :=
  (List.finRange m).filter (fun e => U (G.u e) && U (G.v e))

theorem mem_vertsOf_iff {n : Nat} (U : Fin n → Bool) (v : Fin n) :
    v ∈ vertsOf U ↔ U v = true := by
  unfold vertsOf
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_finRange v, h⟩⟩

theorem noDup_vertsOf {n : Nat} (U : Fin n → Bool) : NoDup (vertsOf U) :=
  noDup_filter U (noDup_finRange n)

theorem mem_vertsOf_ne {n : Nat} {w x : Fin n} (h : x ≠ w) :
    x ∈ vertsOf (fun v => v != w) :=
  (mem_vertsOf_iff (fun v => v != w) x).mpr (bne_eq_true_of_ne h)

theorem u_mem_vertsOf_of_edgesIn {n m : Nat} (G : Multigraph n m) (U : Fin n → Bool)
    (i : Fin (edgesIn G U).length) :
    G.u ((edgesIn G U)[i.val]'i.isLt) ∈ vertsOf U := by
  have hmem := getElem_mem_list (edgesIn G U) i.val i.isLt
  have hpred := mem_filter_pred (p := fun e => U (G.u e) && U (G.v e)) hmem
  exact (mem_vertsOf_iff U _).mpr (Bool.and_eq_true_iff.mp hpred).1

theorem v_mem_vertsOf_of_edgesIn {n m : Nat} (G : Multigraph n m) (U : Fin n → Bool)
    (i : Fin (edgesIn G U).length) :
    G.v ((edgesIn G U)[i.val]'i.isLt) ∈ vertsOf U := by
  have hmem := getElem_mem_list (edgesIn G U) i.val i.isLt
  have hpred := mem_filter_pred (p := fun e => U (G.u e) && U (G.v e)) hmem
  exact (mem_vertsOf_iff U _).mpr (Bool.and_eq_true_iff.mp hpred).2

/-- Induced subgraph `G[U]` on vertex subset `U`, preserving distinct edge IDs. -/
def inducedSubgraph {n m : Nat} (G : Multigraph n m) (U : Fin n → Bool) :
    Multigraph (vertsOf U).length (edgesIn G U).length where
  u := fun i => findFin (vertsOf U) (G.u ((edgesIn G U)[i.val]'i.isLt))
                  (u_mem_vertsOf_of_edgesIn G U i)
  v := fun i => findFin (vertsOf U) (G.v ((edgesIn G U)[i.val]'i.isLt))
                  (v_mem_vertsOf_of_edgesIn G U i)

/-- Restricted terminal predicate on `G[U]`. -/
def inducedTerminals {n : Nat} (U S : Fin n → Bool) : Fin (vertsOf U).length → Bool :=
  fun i => S ((vertsOf U)[i.val]'i.isLt)

theorem inducedSubgraph_verts_eq {n : Nat} (U : Fin n → Bool) :
    (vertsOf U).length = setCard U :=
  length_filter_eq_countP U (List.finRange n)

theorem inducedSubgraph_edges_le {n m : Nat} (G : Multigraph n m) (U : Fin n → Bool) :
    (edgesIn G U).length ≤ m := by
  unfold edgesIn
  rw [length_filter_eq_countP]
  simpa [length_finRange] using
    countP_le_length (fun e => U (G.u e) && U (G.v e)) (List.finRange m)

theorem inducedSubgraph_size_lt {n m : Nat} (G : Multigraph n m) (U : Fin n → Bool)
    (hproper : ∃ v : Fin n, U v = false) :
    (vertsOf U).length < n ∧ (vertsOf U).length + (edgesIn G U).length < n + m := by
  have ⟨v, hv⟩ := hproper
  have hlt : setCard U < n := by
    have := setCard_lt (A := U) (B := fun _ => true) (fun _ _ => rfl) ⟨v, rfl, hv⟩
    rwa [setCard_all] at this
  rw [← inducedSubgraph_verts_eq] at hlt
  have hle := inducedSubgraph_edges_le G U
  exact ⟨hlt, by omega⟩

theorem inducedSubgraph_loopless {n m : Nat} {G : Multigraph n m} (U : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false) :
    ∀ i : Fin (edgesIn G U).length, (inducedSubgraph G U).isLoop i = false := by
  intro i
  unfold Multigraph.isLoop inducedSubgraph
  cases h : (findFin (vertsOf U) _ _ == findFin (vertsOf U) _ _)
  · rfl
  · exfalso
    have heq := beq_iff_eq.mp h
    have hval := congrArg (fun j : Fin (vertsOf U).length => (vertsOf U)[j.val]'j.isLt) heq
    rw [getElem_findFin, getElem_findFin] at hval
    have hl := hloopless ((edgesIn G U)[i.val]'i.isLt)
    unfold Multigraph.isLoop at hl
    rw [hval, beq_self_eq_true] at hl
    cases hl

theorem inducedSubgraph_nonempty {n : Nat} {U S : Fin n → Bool}
    (hS : NonemptySet S) (hsub : ∀ s, S s = true → U s = true) :
    NonemptySet (inducedTerminals U S) := by
  have ⟨s, hs⟩ := hS
  have hmem : s ∈ vertsOf U := (mem_vertsOf_iff U s).mpr (hsub s hs)
  refine ⟨findFin (vertsOf U) s hmem, ?_⟩
  unfold inducedTerminals
  rw [getElem_findFin]
  exact hs

theorem inducedSubgraph_packing_lift {n m k : Nat} (G : Multigraph n m)
    (U S : Fin n → Bool) (hsub : ∀ s, S s = true → U s = true)
    (hpack : HasSteinerTreePacking (inducedSubgraph G U) (inducedTerminals U S) k) :
    HasSteinerTreePacking G S k := by
  refine packing_lift_of_embedding (G' := inducedSubgraph G U)
    (fun i => (vertsOf U)[i.val]'i.isLt)
    (fun j => (edgesIn G U)[j.val]'j.isLt)
    ?_ ?_ ?_ hpack
  · intro _ _ h
    exact getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) h
  · intro e'
    unfold inducedSubgraph
    dsimp only
    rw [getElem_findFin, getElem_findFin]
    exact isLink_self G _
  · intro s hs
    have hmem : s ∈ vertsOf U := (mem_vertsOf_iff U s).mpr (hsub s hs)
    refine ⟨findFin (vertsOf U) s hmem, getElem_findFin _ _ _, ?_⟩
    unfold inducedTerminals
    rw [getElem_findFin]
    exact hs

/-- Extend a Boolean cut on `G[U]` to `G` by assigning `d` outside `U`. -/
def extendInducedCut {n : Nat} (U : Fin n → Bool) (Y : Fin (vertsOf U).length → Bool)
    (d : Bool) (v : Fin n) : Bool :=
  if hv : v ∈ vertsOf U then Y (findFin (vertsOf U) v hv) else d

theorem inducedSubgraph_cutSize_of_component {n m : Nat} (G : Multigraph n m)
    (U : Fin n → Bool) (hzero : G.cutSize U = 0)
    (Y : Fin (vertsOf U).length → Bool) (d : Bool) :
    (inducedSubgraph G U).cutSize Y = G.cutSize (extendInducedCut U Y d) := by
  unfold Multigraph.cutSize inducedSubgraph Multigraph.crosses
  dsimp only
  have hcongr : (List.finRange (edgesIn G U).length).countP
      (fun i => Y (findFin (vertsOf U) (G.u ((edgesIn G U)[i.val]'i.isLt)) (u_mem_vertsOf_of_edgesIn G U i)) !=
                Y (findFin (vertsOf U) (G.v ((edgesIn G U)[i.val]'i.isLt)) (v_mem_vertsOf_of_edgesIn G U i))) =
      (List.finRange (edgesIn G U).length).countP
      (fun i => extendInducedCut U Y d (G.u ((edgesIn G U)[i.val]'i.isLt)) !=
                extendInducedCut U Y d (G.v ((edgesIn G U)[i.val]'i.isLt))) := by
    apply countP_congr
    intro i _
    have hu := u_mem_vertsOf_of_edgesIn G U i
    have hv := v_mem_vertsOf_of_edgesIn G U i
    simp only [extendInducedCut, hu, hv, ↓reduceDIte]
  rw [hcongr]
  rw [countP_finRange_getElem
    (fun e => extendInducedCut U Y d (G.u e) != extendInducedCut U Y d (G.v e)) (edgesIn G U)]
  unfold edgesIn
  apply countP_filter_of_imp
  intro e he
  have hnc : G.crosses U e = false := by
    cases hc : G.crosses U e
    · rfl
    · have hpos : 0 < G.cutSize U :=
        (countP_pos_iff (G.crosses U) (List.finRange m)).mpr ⟨e, mem_finRange e, hc⟩
      omega
  unfold Multigraph.crosses at hnc
  have hu_f : U (G.u e) = false := by
    cases hu : U (G.u e) <;> cases hv : U (G.v e) <;> simp_all
  have hv_f : U (G.v e) = false := by
    cases hu : U (G.u e) <;> cases hv : U (G.v e) <;> simp_all
  have hnu : G.u e ∉ vertsOf U := fun hm => by
    have := (mem_vertsOf_iff U _).mp hm; rw [hu_f] at this; cases this
  have hnv : G.v e ∉ vertsOf U := fun hm => by
    have := (mem_vertsOf_iff U _).mp hm; rw [hv_f] at this; cases this
  simp [extendInducedCut, hnu, hnv]

theorem component_cut_invariant {n m : Nat} (G : Multigraph n m)
    (U S : Fin n → Bool) (L : Nat)
    (hzero : G.cutSize U = 0)
    (_hsub : ∀ s, S s = true → U s = true)
    (hconn : TermEdgeConnAtLeast G S L) :
    TermEdgeConnAtLeast (inducedSubgraph G U) (inducedTerminals U S) L := by
  intro Y ⟨⟨s', hs', hYs'⟩, ⟨t', ht', hYt'⟩⟩
  rw [inducedSubgraph_cutSize_of_component G U hzero Y false]
  apply hconn
  refine ⟨⟨(vertsOf U)[s'.val]'s'.isLt, hs', ?_⟩, ⟨(vertsOf U)[t'.val]'t'.isLt, ht', ?_⟩⟩
  · have hmem := getElem_mem_list (vertsOf U) s'.val s'.isLt
    simp only [extendInducedCut, hmem, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf U)]
    exact hYs'
  · have hmem := getElem_mem_list (vertsOf U) t'.val t'.isLt
    simp only [extendInducedCut, hmem, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf U)]
    exact hYt'

/-! ### 3.5 Splitting Off (`splitOffSame` and `splitOffDiff`) -/

/-- Edge IDs remaining after removing `e1` and `e2`. -/
def keptEdges {m : Nat} (e1 e2 : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun e => (e != e1) && (e != e2))

/-- Splitting off `(e1, e2)` when both edges go to the same neighbor `x = y` (deletes `e1, e2`). -/
def splitOffSame {n m : Nat} (G : Multigraph n m) (e1 e2 : Fin m) :
    Multigraph n (keptEdges e1 e2).length where
  u := fun i => G.u ((keptEdges e1 e2)[i.val]'i.isLt)
  v := fun i => G.v ((keptEdges e1 e2)[i.val]'i.isLt)

theorem keptEdges_length_eq {m : Nat} {e1 e2 : Fin m} (hne : e1 ≠ e2) :
    (keptEdges e1 e2).length + 2 = m := by
  unfold keptEdges
  rw [length_filter_eq_countP]
  have h := countP_remove_two (fun _ : Fin m => true) (noDup_finRange m)
    (mem_finRange e1) (mem_finRange e2) hne
  rw [countP_eq_length_of_true _ (fun _ => rfl), length_finRange] at h
  have hcongr : (List.finRange m).countP (fun x => ((x != e1) && (x != e2)) && true) =
      (List.finRange m).countP (fun x => (x != e1) && (x != e2)) := by
    apply countP_congr; intro x _; simp
  rw [hcongr] at h
  unfold b2n at h; simp at h; omega

theorem splitOffSame_edges_lt {m : Nat} {e1 e2 : Fin m} (hne : e1 ≠ e2) :
    (keptEdges e1 e2).length < m := by
  have := keptEdges_length_eq hne; omega

theorem splitOffSame_cutSize_add {n m : Nat} (G : Multigraph n m) {e1 e2 : Fin m} (hne : e1 ≠ e2)
    (X : Fin n → Bool) :
    (splitOffSame G e1 e2).cutSize X + b2n (G.crosses X e1) + b2n (G.crosses X e2) = G.cutSize X := by
  unfold Multigraph.cutSize splitOffSame Multigraph.crosses
  rw [countP_finRange_getElem (fun e => X (G.u e) != X (G.v e)) (keptEdges e1 e2)]
  unfold keptEdges
  rw [countP_filter_and]
  exact countP_remove_two (G.crosses X) (noDup_finRange m) (mem_finRange e1) (mem_finRange e2) hne

theorem splitOffSame_cutSize {n m : Nat} (G : Multigraph n m) {w x : Fin n} {e1 e2 : Fin m}
    (hne : e1 ≠ e2) (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w x)
    (X : Fin n → Bool) (hXw : X w = false) :
    (splitOffSame G e1 e2).cutSize X = if X x then G.cutSize X - 2 else G.cutSize X := by
  have hadd := splitOffSame_cutSize_add G hne X
  rw [crosses_of_isLink hl1, crosses_of_isLink hl2, hXw] at hadd
  unfold b2n at hadd
  cases hx : X x <;> simp_all <;> omega

theorem splitOffSame_loopless {n m : Nat} {G : Multigraph n m} (e1 e2 : Fin m)
    (hloopless : ∀ e : Fin m, G.isLoop e = false) :
    ∀ i : Fin (keptEdges e1 e2).length, (splitOffSame G e1 e2).isLoop i = false :=
  fun _ => hloopless _

theorem splitOffSame_packing_lift {n m k : Nat} (G : Multigraph n m) (e1 e2 : Fin m)
    (S : Fin n → Bool) (hpack : HasSteinerTreePacking (splitOffSame G e1 e2) S k) :
    HasSteinerTreePacking G S k :=
  packing_lift_of_embedding (G' := splitOffSame G e1 e2) id (fun i => (keptEdges e1 e2)[i.val]'i.isLt)
    (fun _ _ h => getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) h)
    (fun _ => isLink_self G _)
    (fun s hs => ⟨s, rfl, hs⟩)
    hpack

/-- Splitting off `(e1, e2)` when `x ≠ y`: deletes `e1, e2` and adds one new edge joining `x` and `y`. -/
def splitOffDiff {n m : Nat} (G : Multigraph n m) (e1 e2 : Fin m) (x y : Fin n) :
    Multigraph n ((keptEdges e1 e2).length + 1) where
  u := fun i =>
    if h : i.val < (keptEdges e1 e2).length then G.u ((keptEdges e1 e2)[i.val]'h) else x
  v := fun i =>
    if h : i.val < (keptEdges e1 e2).length then G.v ((keptEdges e1 e2)[i.val]'h) else y

/-- The newly added edge ID in `splitOffDiff`. -/
def splitOffNewEdge {m : Nat} (e1 e2 : Fin m) : Fin ((keptEdges e1 e2).length + 1) :=
  ⟨(keptEdges e1 e2).length, Nat.lt_succ_self _⟩

theorem splitOffDiff_edges_eq {m : Nat} {e1 e2 : Fin m} (hne : e1 ≠ e2) :
    (keptEdges e1 e2).length + 1 = m - 1 := by
  have := keptEdges_length_eq hne; omega

theorem splitOffDiff_edges_lt {m : Nat} {e1 e2 : Fin m} (hne : e1 ≠ e2) :
    (keptEdges e1 e2).length + 1 < m := by
  have := keptEdges_length_eq hne; omega

theorem splitOffDiff_loopless {n m : Nat} {G : Multigraph n m} {e1 e2 : Fin m} {x y : Fin n}
    (hloopless : ∀ e : Fin m, G.isLoop e = false) (hxy : x ≠ y) :
    ∀ i : Fin ((keptEdges e1 e2).length + 1), (splitOffDiff G e1 e2 x y).isLoop i = false := by
  intro i
  unfold Multigraph.isLoop splitOffDiff
  by_cases h : i.val < (keptEdges e1 e2).length
  · simp only [h, ↓reduceDIte]
    exact hloopless _
  · simp only [h, ↓reduceDIte]
    cases hb : (x == y)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hxy

theorem countP_finRange_succ_last {k : Nat} (p : Fin (k + 1) → Bool) :
    (List.finRange (k + 1)).countP p =
      (List.finRange k).countP (fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      b2n (p ⟨k, Nat.lt_succ_self k⟩) := by
  induction k with
  | zero =>
    change (List.finRange 1).countP p = 0 + b2n (p ⟨0, Nat.lt_succ_self 0⟩)
    rw [List.finRange_succ, countP_cons_b2n]
    simp [List.finRange]
  | succ k ih =>
    rw [List.finRange_succ (n := k + 1), countP_cons_b2n, countP_map, ih (fun i => p i.succ)]
    rw [List.finRange_succ (n := k), countP_cons_b2n, countP_map]
    have h0 : p 0 = p ⟨(0 : Fin (k + 1)).val, Nat.lt_succ_of_lt (0 : Fin (k + 1)).isLt⟩ :=
      congrArg p (Fin.ext rfl)
    have hlast : p (Fin.succ ⟨k, Nat.lt_succ_self k⟩) = p ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
      congrArg p (Fin.ext rfl)
    have hmid : (List.finRange k).countP (fun i => p (Fin.succ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) =
        (List.finRange k).countP (fun i => p ⟨(Fin.succ i).val, Nat.lt_succ_of_lt (Fin.succ i).isLt⟩) :=
      countP_congr (List.finRange k) (fun i _ => congrArg p (Fin.ext rfl))
    rw [h0, hlast, hmid]
    omega

theorem splitOffDiff_cutSize_eq_add {n m : Nat} (G : Multigraph n m)
    {e1 e2 : Fin m} (hne : e1 ≠ e2) (x y : Fin n) (X : Fin n → Bool) :
    (splitOffDiff G e1 e2 x y).cutSize X + b2n (G.crosses X e1) + b2n (G.crosses X e2) =
      G.cutSize X + b2n (X x != X y) := by
  have hdiff : (splitOffDiff G e1 e2 x y).cutSize X =
      (splitOffSame G e1 e2).cutSize X + b2n (X x != X y) := by
    unfold Multigraph.cutSize
    rw [countP_finRange_succ_last]
    have h1 : (List.finRange (keptEdges e1 e2).length).countP
        (fun i => (splitOffDiff G e1 e2 x y).crosses X ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (List.finRange (keptEdges e1 e2).length).countP ((splitOffSame G e1 e2).crosses X) := by
      unfold Multigraph.crosses splitOffDiff splitOffSame
      apply countP_congr
      intro i _
      simp [i.isLt]
    have h2 : (splitOffDiff G e1 e2 x y).crosses X ⟨(keptEdges e1 e2).length, Nat.lt_succ_self _⟩ =
        (X x != X y) := by
      unfold Multigraph.crosses splitOffDiff
      simp [Nat.lt_irrefl]
    rw [h1, h2]
  have hsame := splitOffSame_cutSize_add G hne X
  omega

theorem splitOffDiff_cutSize_add {n m : Nat} (G : Multigraph n m)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hne : e1 ≠ e2) (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (X : Fin n → Bool) (hXw : X w = false) :
    (splitOffDiff G e1 e2 x y).cutSize X + 2 * b2n (X x && X y) = G.cutSize X := by
  have h := splitOffDiff_cutSize_eq_add G hne x y X
  rw [crosses_of_isLink hl1, crosses_of_isLink hl2, hXw] at h
  unfold b2n at h ⊢
  cases hx : X x <;> cases hy : X y <;> simp_all <;> omega

theorem splitOffDiff_cutSize {n m : Nat} (G : Multigraph n m)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hne : e1 ≠ e2) (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (X : Fin n → Bool) (hXw : X w = false) :
    (splitOffDiff G e1 e2 x y).cutSize X =
      if (X x && X y) then G.cutSize X - 2 else G.cutSize X := by
  have h := splitOffDiff_cutSize_add G hne hl1 hl2 X hXw
  unfold b2n at h
  cases hx : (X x && X y) <;> simp_all <;> omega

/-- Lift a single subgraph of `splitOffDiff` into `G`, replacing the new edge `xy` by `{e1, e2}` + `w` if used. -/
def liftSplitOffSubgraph {n m : Nat} {G : Multigraph n m}
    {w x y : Fin n} {e1 e2 : Fin m}
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (H' : Subgraph (splitOffDiff G e1 e2 x y)) : Subgraph G where
  verts := fun v =>
    H'.verts v || (H'.edges (splitOffNewEdge e1 e2) && (v == w))
  edges := fun e =>
    (H'.edges (splitOffNewEdge e1 e2) && ((e == e1) || (e == e2))) ||
    (List.finRange (keptEdges e1 e2).length).any (fun i =>
      ((keptEdges e1 e2)[i.val]'i.isLt == e) && H'.edges ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  u_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl hnew =>
      have ⟨huse, h12⟩ := Bool.and_eq_true_iff.mp hnew
      have hx_mem : H'.verts x = true := by
        have hu := H'.u_mem (splitOffNewEdge e1 e2) huse
        simpa [splitOffDiff, splitOffNewEdge, Nat.lt_irrefl] using hu
      have hy_mem : H'.verts y = true := by
        have hv := H'.v_mem (splitOffNewEdge e1 e2) huse
        simpa [splitOffDiff, splitOffNewEdge, Nat.lt_irrefl] using hv
      cases Bool.or_eq_true_iff.mp h12 with
      | inl he1 =>
        have heq : e = e1 := beq_iff_eq.mp he1
        subst heq
        cases hl1 with
        | inl h => rw [h.1]; simp [huse]
        | inr h => rw [h.1]; simp [hx_mem]
      | inr he2 =>
        have heq : e = e2 := beq_iff_eq.mp he2
        subst heq
        cases hl2 with
        | inl h => rw [h.1]; simp [huse]
        | inr h => rw [h.1]; simp [hy_mem]
    | inr hold =>
      have ⟨i, _, hi⟩ := List.any_eq_true.mp hold
      have ⟨heq, hHi⟩ := Bool.and_eq_true_iff.mp hi
      have h1 : (keptEdges e1 e2)[i.val]'i.isLt = e := beq_iff_eq.mp heq
      have hu := H'.u_mem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hHi
      simp only [splitOffDiff, i.isLt, ↓reduceDIte, h1] at hu
      simp [hu]
  v_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl hnew =>
      have ⟨huse, h12⟩ := Bool.and_eq_true_iff.mp hnew
      have hx_mem : H'.verts x = true := by
        have hu := H'.u_mem (splitOffNewEdge e1 e2) huse
        simpa [splitOffDiff, splitOffNewEdge, Nat.lt_irrefl] using hu
      have hy_mem : H'.verts y = true := by
        have hv := H'.v_mem (splitOffNewEdge e1 e2) huse
        simpa [splitOffDiff, splitOffNewEdge, Nat.lt_irrefl] using hv
      cases Bool.or_eq_true_iff.mp h12 with
      | inl he1 =>
        have heq : e = e1 := beq_iff_eq.mp he1
        subst heq
        cases hl1 with
        | inl h => rw [h.2]; simp [hx_mem]
        | inr h => rw [h.2]; simp [huse]
      | inr he2 =>
        have heq : e = e2 := beq_iff_eq.mp he2
        subst heq
        cases hl2 with
        | inl h => rw [h.2]; simp [hy_mem]
        | inr h => rw [h.2]; simp [huse]
    | inr hold =>
      have ⟨i, _, hi⟩ := List.any_eq_true.mp hold
      have ⟨heq, hHi⟩ := Bool.and_eq_true_iff.mp hi
      have h1 : (keptEdges e1 e2)[i.val]'i.isLt = e := beq_iff_eq.mp heq
      have hv := H'.v_mem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hHi
      simp only [splitOffDiff, i.isLt, ↓reduceDIte, h1] at hv
      simp [hv]

/-- Map a walk in `H'` (a subgraph of `splitOffDiff`) to a walk in `liftSplitOffSubgraph`. -/
def liftSplitOffWalk {n m : Nat} {G : Multigraph n m}
    {w x y : Fin n} {e1 e2 : Fin m}
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    {H' : Subgraph (splitOffDiff G e1 e2 x y)} {a b : Fin n} :
    Walk H' a b → Walk (liftSplitOffSubgraph hl1 hl2 H') a b
  | .nil ha => .nil (by simp [liftSplitOffSubgraph, ha])
  | @Walk.cons _ _ _ _ a' y' _ i hi hlink rest =>
    let rest' := liftSplitOffWalk hl1 hl2 rest
    if hlt : i.val < (keptEdges e1 e2).length then
      have he_mem : (liftSplitOffSubgraph hl1 hl2 H').edges ((keptEdges e1 e2)[i.val]'hlt) = true := by
        unfold liftSplitOffSubgraph
        apply Bool.or_eq_true_iff.mpr
        right
        apply List.any_eq_true.mpr
        exact ⟨⟨i.val, hlt⟩, mem_finRange _, by simp [hi]⟩
      have hl_old : G.isLink ((keptEdges e1 e2)[i.val]'hlt) a' y' := by
        simpa [Multigraph.isLink, splitOffDiff, hlt] using hlink
      .cons ((keptEdges e1 e2)[i.val]'hlt) he_mem hl_old rest'
    else
      have hieq : i = splitOffNewEdge e1 e2 := by
        apply Fin.ext; simp only [splitOffNewEdge]; have := i.isLt; omega
      have huse : H'.edges (splitOffNewEdge e1 e2) = true := hieq ▸ hi
      have he1_mem : (liftSplitOffSubgraph hl1 hl2 H').edges e1 = true := by
        simp [liftSplitOffSubgraph, huse]
      have he2_mem : (liftSplitOffSubgraph hl1 hl2 H').edges e2 = true := by
        simp [liftSplitOffSubgraph, huse]
      have hlink_xy : (x = a' ∧ y = y') ∨ (x = y' ∧ y = a') := by
        simpa [Multigraph.isLink, splitOffDiff, hlt] using hlink
      if hdir : x = a' ∧ y = y' then
        .cons e1 he1_mem (hdir.1 ▸ isLink_symm hl1)
          (.cons e2 he2_mem (hdir.2 ▸ hl2) rest')
      else
        have hdir' : x = y' ∧ y = a' := by
          cases hlink_xy with
          | inl h => exact absurd h hdir
          | inr h => exact h
        .cons e2 he2_mem (hdir'.2 ▸ isLink_symm hl2)
          (.cons e1 he1_mem (hdir'.1 ▸ hl1) rest')

/-- Lift ANY `k`-Steiner tree packing from `splitOffDiff G e1 e2 x y` to `G`. -/
theorem splitOffDiff_packing_lift {n m k : Nat} (G : Multigraph n m)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (S : Fin n → Bool)
    (hpack : HasSteinerTreePacking (splitOffDiff G e1 e2 x y) S k) :
    HasSteinerTreePacking G S k := by
  have ⟨T', htrees, hdisj⟩ := hpack
  apply packing_of_edgeDisjoint_connected (fun i => liftSplitOffSubgraph hl1 hl2 (T' i))
  · intro i
    have hconn := (htrees i).1
    refine ⟨?_, ?_⟩
    · have ⟨a, ha⟩ := hconn.1
      exact ⟨a, by simp [liftSplitOffSubgraph, ha]⟩
    · intro a b ha hb
      -- Helper: every vertex in `liftSplitOffSubgraph` connects to some vertex in `(T' i).verts`.
      have hreach : ∀ v, (liftSplitOffSubgraph hl1 hl2 (T' i)).verts v = true →
          ∃ v0, (T' i).verts v0 = true ∧ Nonempty (Walk (liftSplitOffSubgraph hl1 hl2 (T' i)) v v0) := by
        intro v hv
        cases Bool.or_eq_true_iff.mp hv with
        | inl hTv => exact ⟨v, hTv, ⟨.nil hv⟩⟩
        | inr hwv =>
          have ⟨huse, hvw⟩ := Bool.and_eq_true_iff.mp hwv
          have hveq : v = w := beq_iff_eq.mp hvw
          subst hveq
          have hx_mem : (T' i).verts x = true := by
            have hu := (T' i).u_mem (splitOffNewEdge e1 e2) huse
            simpa [splitOffDiff, splitOffNewEdge, Nat.lt_irrefl] using hu
          have he1_mem : (liftSplitOffSubgraph hl1 hl2 (T' i)).edges e1 = true := by
            simp [liftSplitOffSubgraph, huse]
          exact ⟨x, hx_mem, ⟨.cons e1 he1_mem hl1 (.nil (by simp [liftSplitOffSubgraph, hx_mem]))⟩⟩
      have ⟨a0, ha0, ⟨wa⟩⟩ := hreach a ha
      have ⟨b0, hb0, ⟨wb⟩⟩ := hreach b hb
      have ⟨wab⟩ := hconn.2 a0 b0 ha0 hb0
      exact ⟨wa.append ((liftSplitOffWalk hl1 hl2 wab).append wb.reverse)⟩
  · intro i s hs
    simp [liftSplitOffSubgraph, (htrees i).2.2 s hs]
  · intro i j hij e hei
    cases hej : (liftSplitOffSubgraph hl1 hl2 (T' j)).edges e
    · rfl
    · exfalso
      -- Helper: no element of `keptEdges e1 e2` equals `e1` or `e2`.
      have hnot12 : ∀ idx : Fin (keptEdges e1 e2).length,
          (keptEdges e1 e2)[idx.val]'idx.isLt ≠ e1 ∧ (keptEdges e1 e2)[idx.val]'idx.isLt ≠ e2 := by
        intro idx
        have hmem := getElem_mem_list (keptEdges e1 e2) idx.val idx.isLt
        have hpred := mem_filter_pred (p := fun e => (e != e1) && (e != e2)) hmem
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpred
        exact ⟨fun heq => by simp [heq] at h1, fun heq => by simp [heq] at h2⟩
      cases Bool.or_eq_true_iff.mp hei with
      | inl hi_new =>
        have ⟨huse_i, h12_i⟩ := Bool.and_eq_true_iff.mp hi_new
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨huse_j, _⟩ := Bool.and_eq_true_iff.mp hj_new
          have := hdisj i j hij (splitOffNewEdge e1 e2) huse_i
          rw [this] at huse_j; cases huse_j
        | inr hj_old =>
          have ⟨idx, _, hidx⟩ := List.any_eq_true.mp hj_old
          have heq : (keptEdges e1 e2)[idx.val]'idx.isLt = e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx).1
          cases Bool.or_eq_true_iff.mp h12_i with
          | inl h => exact (hnot12 idx).1 (heq.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx).2 (heq.trans (beq_iff_eq.mp h))
      | inr hi_old =>
        have ⟨idx1, _, hidx1⟩ := List.any_eq_true.mp hi_old
        have ⟨heq1, hTi1⟩ := Bool.and_eq_true_iff.mp hidx1
        have h1 : (keptEdges e1 e2)[idx1.val]'idx1.isLt = e := beq_iff_eq.mp heq1
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨_, h12_j⟩ := Bool.and_eq_true_iff.mp hj_new
          cases Bool.or_eq_true_iff.mp h12_j with
          | inl h => exact (hnot12 idx1).1 (h1.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx1).2 (h1.trans (beq_iff_eq.mp h))
        | inr hj_old =>
          have ⟨idx2, _, hidx2⟩ := List.any_eq_true.mp hj_old
          have ⟨heq2, hTj2⟩ := Bool.and_eq_true_iff.mp hidx2
          have h2 : (keptEdges e1 e2)[idx2.val]'idx2.isLt = e := beq_iff_eq.mp heq2
          have hidx_eq : idx1 = idx2 :=
            getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) (h1.trans h2.symm)
          subst hidx_eq
          have := hdisj i j hij ⟨idx1.val, Nat.lt_succ_of_lt idx1.isLt⟩ hTi1
          rw [this] at hTj2; cases hTj2

/-- Specialization of `splitOffDiff_packing_lift` to `k = 2`. -/
theorem splitOffDiff_packing2_lift {n m : Nat} (G : Multigraph n m)
    {w x y : Fin n} {e1 e2 : Fin m}
    (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (S : Fin n → Bool)
    (hpack : HasSteinerTreePacking (splitOffDiff G e1 e2 x y) S 2) :
    HasSteinerTreePacking G S 2 :=
  splitOffDiff_packing_lift G hl1 hl2 S hpack

/-! ### 3.6 Deleting a Vertex (`deleteVert`) and Deleting a Vertex + Adding Edge (`deleteVertAddEdge`) -/

/-- Delete a single vertex `w` and all edges incident to `w`. -/
def deleteVert {n m : Nat} (G : Multigraph n m) (w : Fin n) :
    Multigraph (vertsOf (fun v => v != w)).length (edgesIn G (fun v => v != w)).length :=
  inducedSubgraph G (fun v => v != w)

/-- Restricted terminals after deleting `w`. -/
def deleteVertTerminals {n : Nat} (w : Fin n) (S : Fin n → Bool) :
    Fin (vertsOf (fun v => v != w)).length → Bool :=
  inducedTerminals (fun v => v != w) S

theorem deleteVert_verts_eq {n : Nat} (w : Fin n) :
    (vertsOf (fun v : Fin n => v != w)).length = n - 1 := by
  rw [inducedSubgraph_verts_eq]
  exact countP_finRange_ne w

theorem deleteVert_size_lt {n m : Nat} (G : Multigraph n m) (w : Fin n) :
    (vertsOf (fun v => v != w)).length < n ∧
    (vertsOf (fun v => v != w)).length + (edgesIn G (fun v => v != w)).length < n + m :=
  inducedSubgraph_size_lt G (fun v => v != w) ⟨w, by simp⟩

theorem deleteVert_nonempty {n : Nat} {w : Fin n} {S : Fin n → Bool}
    (hS : NonemptySet S) (hwS : S w = false) :
    NonemptySet (deleteVertTerminals w S) := by
  apply inducedSubgraph_nonempty hS
  intro s hs
  exact bne_eq_true_of_ne (fun h => by rw [h, hwS] at hs; cases hs)

theorem deleteVert_packing_lift {n m k : Nat} (G : Multigraph n m) (w : Fin n) (S : Fin n → Bool)
    (hwS : S w = false)
    (hpack : HasSteinerTreePacking (deleteVert G w) (deleteVertTerminals w S) k) :
    HasSteinerTreePacking G S k := by
  apply inducedSubgraph_packing_lift G (fun v => v != w) S _ hpack
  intro s hs
  cases h : (s == w)
  · simp [bne, h]
  · rw [beq_iff_eq.mp h, hwS] at hs; cases hs

/-- If `w ∉ S` and every non-loop edge incident to `w` joins `w` to the same vertex `x ≠ w`
(covering `d(w) = 0`, `d(w) = 1`, and parallel degree-2/k edges to a single neighbor `x`),
then deleting `w` preserves every cut size via extending `Y` with `X w = Y x`. -/
theorem deleteVert_cutSize_of_single_neighbor {n m : Nat} (G : Multigraph n m)
    {w x : Fin n} (hxw : x ≠ w)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false → G.isLink e w x)
    (Y : Fin (vertsOf (fun v => v != w)).length → Bool) :
    let hx_mem : x ∈ vertsOf (fun v => v != w) := mem_vertsOf_ne hxw
    let X : Fin n → Bool := extendInducedCut (fun v => v != w) Y (Y (findFin _ x hx_mem))
    (deleteVert G w).cutSize Y = G.cutSize X := by
  intro hx_mem X
  unfold deleteVert Multigraph.cutSize inducedSubgraph Multigraph.crosses
  dsimp only
  have hcongr : (List.finRange (edgesIn G (fun v => v != w)).length).countP
      (fun i => Y (findFin _ (G.u ((edgesIn G (fun v => v != w))[i.val]'i.isLt)) (u_mem_vertsOf_of_edgesIn G _ i)) !=
                Y (findFin _ (G.v ((edgesIn G (fun v => v != w))[i.val]'i.isLt)) (v_mem_vertsOf_of_edgesIn G _ i))) =
      (List.finRange (edgesIn G (fun v => v != w)).length).countP
      (fun i => X (G.u ((edgesIn G (fun v => v != w))[i.val]'i.isLt)) !=
                X (G.v ((edgesIn G (fun v => v != w))[i.val]'i.isLt))) := by
    apply countP_congr
    intro i _
    have hu := u_mem_vertsOf_of_edgesIn G (fun v => v != w) i
    have hv := v_mem_vertsOf_of_edgesIn G (fun v => v != w) i
    simp only [X, extendInducedCut, hu, hv, ↓reduceDIte]
  rw [hcongr, countP_finRange_getElem (fun e => X (G.u e) != X (G.v e)) (edgesIn G (fun v => v != w))]
  unfold edgesIn
  apply countP_filter_of_imp
  intro e he
  have hinc : isIncident G w e = true := by
    unfold isIncident
    cases hu : (G.u e == w) <;> cases hv : (G.v e == w) <;> simp_all [bne]
  cases hloop : G.isLoop e
  · have hlink := hnb e hinc hloop
    have hXw : X w = Y (findFin _ x hx_mem) := by
      have hnw : w ∉ vertsOf (fun v => v != w) := fun hm => by
        have := (mem_vertsOf_iff _ w).mp hm; simp at this
      simp [X, extendInducedCut, hnw]
    have hXx : X x = Y (findFin _ x hx_mem) := by
      simp [X, extendInducedCut, hx_mem]
    change G.crosses X e = false
    rw [crosses_of_isLink hlink, hXw, hXx]
    simp
  · exact loop_not_crosses G X e hloop

theorem deleteVert_termEdgeConn_of_single_neighbor {n m : Nat} (G : Multigraph n m)
    {w x : Fin n} (S : Fin n → Bool) (L : Nat)
    (_hwS : S w = false) (hxw : x ≠ w)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false → G.isLink e w x)
    (hconn : TermEdgeConnAtLeast G S L) :
    TermEdgeConnAtLeast (deleteVert G w) (deleteVertTerminals w S) L := by
  intro Y ⟨⟨s', hs', hYs'⟩, ⟨t', ht', hYt'⟩⟩
  rw [deleteVert_cutSize_of_single_neighbor G hxw hnb Y]
  apply hconn
  refine ⟨⟨(vertsOf (fun v => v != w))[s'.val]'s'.isLt, hs', ?_⟩,
          ⟨(vertsOf (fun v => v != w))[t'.val]'t'.isLt, ht', ?_⟩⟩
  · have hm := getElem_mem_list (vertsOf (fun v => v != w)) s'.val s'.isLt
    simp only [extendInducedCut, hm, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf _)]
    exact hYs'
  · have hm := getElem_mem_list (vertsOf (fun v => v != w)) t'.val t'.isLt
    simp only [extendInducedCut, hm, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf _)]
    exact hYt'

/-- Delete vertex `w` and add a single new edge joining `x` and `y` (`x ≠ w`, `y ≠ w`).
Handles both `d(w) = 2` (neighbors `x, y`) and `d(w) = 3` with parallel edges (`2` to `x`, `1` to `y`). -/
def deleteVertAddEdge {n m : Nat} (G : Multigraph n m) (w x y : Fin n)
    (hxw : x ≠ w) (hyw : y ≠ w) :
    Multigraph (vertsOf (fun v => v != w)).length ((edgesIn G (fun v => v != w)).length + 1) :=
  { u := fun i =>
      if h : i.val < (edgesIn G (fun v => v != w)).length then
        (deleteVert G w).u ⟨i.val, h⟩
      else
        findFin (vertsOf (fun v => v != w)) x (mem_vertsOf_ne hxw)
    v := fun i =>
      if h : i.val < (edgesIn G (fun v => v != w)).length then
        (deleteVert G w).v ⟨i.val, h⟩
      else
        findFin (vertsOf (fun v => v != w)) y (mem_vertsOf_ne hyw) }

/-- The newly added edge ID in `deleteVertAddEdge`. -/
def deleteVertAddNewEdge {n m : Nat} (G : Multigraph n m) (w : Fin n) :
    Fin ((edgesIn G (fun v => v != w)).length + 1) :=
  ⟨(edgesIn G (fun v => v != w)).length, Nat.lt_succ_self _⟩

theorem deleteVertAddEdge_size_lt {n m : Nat} (G : Multigraph n m) (w : Fin n)
    {e1 e2 : Fin m} (hne : e1 ≠ e2)
    (hinc1 : isIncident G w e1 = true) (hinc2 : isIncident G w e2 = true) :
    (vertsOf (fun v => v != w)).length < n ∧
    (edgesIn G (fun v => v != w)).length + 1 < m := by
  have hvlt := (deleteVert_size_lt G w).1
  have hnot1 : ((G.u e1 != w) && (G.v e1 != w)) = false := by
    unfold isIncident at hinc1
    cases h1 : (G.u e1 == w) <;> cases h2 : (G.v e1 == w) <;> simp_all [bne]
  have hnot2 : ((G.u e2 != w) && (G.v e2 != w)) = false := by
    unfold isIncident at hinc2
    cases h1 : (G.u e2 == w) <;> cases h2 : (G.v e2 == w) <;> simp_all [bne]
  have hle : (edgesIn G (fun v => v != w)).length ≤ (keptEdges e1 e2).length := by
    unfold edgesIn keptEdges
    rw [length_filter_eq_countP, length_filter_eq_countP]
    apply countP_le_of_imp
    intro e he
    have h1 : (e != e1) = true := by
      cases h : (e == e1)
      · simp [bne, h]
      · rw [beq_iff_eq.mp h, hnot1] at he; cases he
    have h2 : (e != e2) = true := by
      cases h : (e == e2)
      · simp [bne, h]
      · rw [beq_iff_eq.mp h, hnot2] at he; cases he
    simp [h1, h2]
  have hklt := keptEdges_length_eq hne
  exact ⟨hvlt, by omega⟩

theorem deleteVertAddEdge_loopless {n m : Nat} {G : Multigraph n m}
    {w x y : Fin n} (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hloopless : ∀ e : Fin m, G.isLoop e = false) :
    ∀ i : Fin ((edgesIn G (fun v => v != w)).length + 1),
      (deleteVertAddEdge G w x y hxw hyw).isLoop i = false := by
  intro i
  unfold Multigraph.isLoop deleteVertAddEdge
  by_cases h : i.val < (edgesIn G (fun v => v != w)).length
  · simp only [h, ↓reduceDIte]
    exact inducedSubgraph_loopless (fun v => v != w) hloopless ⟨i.val, h⟩
  · simp only [h, ↓reduceDIte]
    cases hb : (findFin _ x _ == findFin _ y _)
    · rfl
    · exfalso
      have heq := beq_iff_eq.mp hb
      have hval := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length =>
        (vertsOf (fun v => v != w))[j.val]'j.isLt) heq
      rw [getElem_findFin, getElem_findFin] at hval
      exact hxy hval

/-- Exact cut-size invariance for `deleteVertAddEdge`:
if every non-loop edge incident to `w` either joins `w` to `x` or equals `e_y` (joining `w` to `y`),
then for every cut `Y` of `deleteVertAddEdge G w x y`, extending `Y` with `X w = Y x` gives
`(deleteVertAddEdge G w x y).cutSize Y = G.cutSize X`! -/
theorem deleteVertAddEdge_cutSize {n m : Nat} (G : Multigraph n m)
    {w x y : Fin n} (hxw : x ≠ w) (hyw : y ≠ w)
    {e_y : Fin m} (hly : G.isLink e_y w y)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false →
      G.isLink e w x ∨ e = e_y)
    (Y : Fin (vertsOf (fun v => v != w)).length → Bool) :
    let X : Fin n → Bool :=
      extendInducedCut (fun v => v != w) Y (Y (findFin (vertsOf (fun v => v != w)) x (mem_vertsOf_ne hxw)))
    (deleteVertAddEdge G w x y hxw hyw).cutSize Y = G.cutSize X := by
  intro X
  have hx : x ∈ vertsOf (fun v => v != w) := mem_vertsOf_ne hxw
  have hy : y ∈ vertsOf (fun v => v != w) := mem_vertsOf_ne hyw
  have hnw : w ∉ vertsOf (fun v => v != w) := fun hm => by
    have := (mem_vertsOf_iff _ w).mp hm; simp at this
  have hXw : X w = Y (findFin (vertsOf (fun v => v != w)) x hx) := by
    simp [X, extendInducedCut, hnw]
  have hXx : X x = Y (findFin (vertsOf (fun v => v != w)) x hx) := by
    simp [X, extendInducedCut, hx]
  have hXy : X y = Y (findFin (vertsOf (fun v => v != w)) y hy) := by
    simp [X, extendInducedCut, hy]
  unfold Multigraph.cutSize
  rw [countP_finRange_succ_last]
  have hnew : (deleteVertAddEdge G w x y hxw hyw).crosses Y
      ⟨(edgesIn G (fun v => v != w)).length, Nat.lt_succ_self _⟩ = G.crosses X e_y := by
    rw [crosses_of_isLink hly, hXw, hXy]
    unfold Multigraph.crosses deleteVertAddEdge
    simp
  have hold : (List.finRange (edgesIn G (fun v => v != w)).length).countP
      (fun i => (deleteVertAddEdge G w x y hxw hyw).crosses Y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      (List.finRange m).countP (fun e => (e != e_y) && G.crosses X e) := by
    have h1 : (List.finRange (edgesIn G (fun v => v != w)).length).countP
        (fun i => (deleteVertAddEdge G w x y hxw hyw).crosses Y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
        (List.finRange (edgesIn G (fun v => v != w)).length).countP
        (fun i => G.crosses X ((edgesIn G (fun v => v != w))[i.val]'i.isLt)) := by
      apply countP_congr
      intro i _
      have hu := u_mem_vertsOf_of_edgesIn G (fun v => v != w) i
      have hv := v_mem_vertsOf_of_edgesIn G (fun v => v != w) i
      unfold Multigraph.crosses deleteVertAddEdge deleteVert inducedSubgraph
      simp only [i.isLt, ↓reduceDIte, X, extendInducedCut, hu, hv]
    rw [h1, countP_finRange_getElem (G.crosses X) (edgesIn G (fun v => v != w))]
    unfold edgesIn
    rw [countP_filter_and]
    apply countP_congr
    intro e _
    cases hU : ((G.u e != w) && (G.v e != w))
    · have hinc : isIncident G w e = true := by
        unfold isIncident
        cases hu : (G.u e == w) <;> cases hv : (G.v e == w) <;> simp_all [bne]
      cases heq : (e == e_y)
      · have hne : e ≠ e_y := fun h => by simp [h] at heq
        have hcross_f : G.crosses X e = false := by
          cases hloop : G.isLoop e
          · cases hnb e hinc hloop with
            | inl hwx => rw [crosses_of_isLink hwx, hXw, hXx]; simp
            | inr h => exact absurd h hne
          · exact loop_not_crosses G X e hloop
        simp [hcross_f]
      · simp [bne, heq]
    · have hne : (e != e_y) = true := by
        cases heq : (e == e_y)
        · simp [bne, heq]
        · exfalso
          have h1 := beq_iff_eq.mp heq
          subst h1
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hU
          cases hly with
          | inl h => rw [h.1] at h1; simp at h1
          | inr h => rw [h.2] at h2; simp at h2
      simp [hne]
  rw [hold, hnew]
  exact countP_remove_one (G.crosses X) (noDup_finRange m) (mem_finRange e_y)

theorem deleteVertAddEdge_termEdgeConn {n m : Nat} (G : Multigraph n m)
    {w x y : Fin n} (S : Fin n → Bool) (L : Nat)
    (_hwS : S w = false) (hxw : x ≠ w) (hyw : y ≠ w)
    {e_y : Fin m} (hly : G.isLink e_y w y)
    (hnb : ∀ e : Fin m, isIncident G w e = true → G.isLoop e = false →
      G.isLink e w x ∨ e = e_y)
    (hconn : TermEdgeConnAtLeast G S L) :
    TermEdgeConnAtLeast (deleteVertAddEdge G w x y hxw hyw) (deleteVertTerminals w S) L := by
  intro Y ⟨⟨s', hs', hYs'⟩, ⟨t', ht', hYt'⟩⟩
  rw [deleteVertAddEdge_cutSize G hxw hyw hly hnb Y]
  apply hconn
  refine ⟨⟨(vertsOf (fun v => v != w))[s'.val]'s'.isLt, hs', ?_⟩,
          ⟨(vertsOf (fun v => v != w))[t'.val]'t'.isLt, ht', ?_⟩⟩
  · have hm := getElem_mem_list (vertsOf (fun v => v != w)) s'.val s'.isLt
    simp only [extendInducedCut, hm, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf _)]
    exact hYs'
  · have hm := getElem_mem_list (vertsOf (fun v => v != w)) t'.val t'.isLt
    simp only [extendInducedCut, hm, ↓reduceDIte, findFin_getElem_of_noDup (noDup_vertsOf _)]
    exact hYt'

/-- Lift a subgraph of `deleteVertAddEdge G w x y` into `G` using `e1` (`w-x`) and `e2` (`w-y`). -/
def liftDeleteVertAddSubgraph {n m : Nat} {G : Multigraph n m}
    {w x y : Fin n} (hxw : x ≠ w) (hyw : y ≠ w)
    {e1 e2 : Fin m} (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (H' : Subgraph (deleteVertAddEdge G w x y hxw hyw)) : Subgraph G where
  verts := fun v =>
    (List.finRange (vertsOf (fun z => z != w)).length).any
      (fun i => ((vertsOf (fun z => z != w))[i.val]'i.isLt == v) && H'.verts i) ||
    (H'.edges (deleteVertAddNewEdge G w) && (v == w))
  edges := fun e =>
    (H'.edges (deleteVertAddNewEdge G w) && ((e == e1) || (e == e2))) ||
    (List.finRange (edgesIn G (fun z => z != w)).length).any (fun i =>
      ((edgesIn G (fun z => z != w))[i.val]'i.isLt == e) && H'.edges ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
  u_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl hnew =>
      have ⟨huse, h12⟩ := Bool.and_eq_true_iff.mp hnew
      have hx_mem : (List.finRange (vertsOf (fun z => z != w)).length).any
          (fun i => ((vertsOf (fun z => z != w))[i.val]'i.isLt == x) && H'.verts i) = true := by
        have hu := H'.u_mem (deleteVertAddNewEdge G w) huse
        simp only [deleteVertAddEdge, deleteVertAddNewEdge, Nat.lt_irrefl, ↓reduceDIte] at hu
        exact List.any_eq_true.mpr ⟨findFin (vertsOf (fun z => z != w)) x (mem_vertsOf_ne hxw),
          mem_finRange _, by rw [getElem_findFin]; simp [hu]⟩
      have hy_mem : (List.finRange (vertsOf (fun z => z != w)).length).any
          (fun i => ((vertsOf (fun z => z != w))[i.val]'i.isLt == y) && H'.verts i) = true := by
        have hv := H'.v_mem (deleteVertAddNewEdge G w) huse
        simp only [deleteVertAddEdge, deleteVertAddNewEdge, Nat.lt_irrefl, ↓reduceDIte] at hv
        exact List.any_eq_true.mpr ⟨findFin (vertsOf (fun z => z != w)) y (mem_vertsOf_ne hyw),
          mem_finRange _, by rw [getElem_findFin]; simp [hv]⟩
      cases Bool.or_eq_true_iff.mp h12 with
      | inl he1 =>
        have heq : e = e1 := beq_iff_eq.mp he1; subst heq
        cases hl1 with
        | inl h => rw [h.1]; simp [huse]
        | inr h => rw [h.1]; simp [hx_mem]
      | inr he2 =>
        have heq : e = e2 := beq_iff_eq.mp he2; subst heq
        cases hl2 with
        | inl h => rw [h.1]; simp [huse]
        | inr h => rw [h.1]; simp [hy_mem]
    | inr hold =>
      have ⟨i, _, hi⟩ := List.any_eq_true.mp hold
      have ⟨heq, hHi⟩ := Bool.and_eq_true_iff.mp hi
      have h1 : (edgesIn G (fun z => z != w))[i.val]'i.isLt = e := beq_iff_eq.mp heq
      have hu := H'.u_mem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hHi
      simp only [deleteVertAddEdge, i.isLt, ↓reduceDIte, deleteVert, inducedSubgraph] at hu
      apply Bool.or_eq_true_iff.mpr; left
      apply List.any_eq_true.mpr
      refine ⟨findFin (vertsOf (fun z => z != w)) (G.u ((edgesIn G (fun z => z != w))[i.val]'i.isLt))
                (u_mem_vertsOf_of_edgesIn G _ i),
        mem_finRange _, ?_⟩
      rw [getElem_findFin]
      have hbeq : (G.u ((edgesIn G (fun z => z != w))[i.val]'i.isLt) == G.u e) = true := by
        rw [h1]; exact beq_self_eq_true _
      simp [hbeq, hu]
  v_mem := fun e he => by
    cases Bool.or_eq_true_iff.mp he with
    | inl hnew =>
      have ⟨huse, h12⟩ := Bool.and_eq_true_iff.mp hnew
      have hx_mem : (List.finRange (vertsOf (fun z => z != w)).length).any
          (fun i => ((vertsOf (fun z => z != w))[i.val]'i.isLt == x) && H'.verts i) = true := by
        have hu := H'.u_mem (deleteVertAddNewEdge G w) huse
        simp only [deleteVertAddEdge, deleteVertAddNewEdge, Nat.lt_irrefl, ↓reduceDIte] at hu
        exact List.any_eq_true.mpr ⟨findFin (vertsOf (fun z => z != w)) x (mem_vertsOf_ne hxw),
          mem_finRange _, by rw [getElem_findFin]; simp [hu]⟩
      have hy_mem : (List.finRange (vertsOf (fun z => z != w)).length).any
          (fun i => ((vertsOf (fun z => z != w))[i.val]'i.isLt == y) && H'.verts i) = true := by
        have hv := H'.v_mem (deleteVertAddNewEdge G w) huse
        simp only [deleteVertAddEdge, deleteVertAddNewEdge, Nat.lt_irrefl, ↓reduceDIte] at hv
        exact List.any_eq_true.mpr ⟨findFin (vertsOf (fun z => z != w)) y (mem_vertsOf_ne hyw),
          mem_finRange _, by rw [getElem_findFin]; simp [hv]⟩
      cases Bool.or_eq_true_iff.mp h12 with
      | inl he1 =>
        have heq : e = e1 := beq_iff_eq.mp he1; subst heq
        cases hl1 with
        | inl h => rw [h.2]; simp [hx_mem]
        | inr h => rw [h.2]; simp [huse]
      | inr he2 =>
        have heq : e = e2 := beq_iff_eq.mp he2; subst heq
        cases hl2 with
        | inl h => rw [h.2]; simp [hy_mem]
        | inr h => rw [h.2]; simp [huse]
    | inr hold =>
      have ⟨i, _, hi⟩ := List.any_eq_true.mp hold
      have ⟨heq, hHi⟩ := Bool.and_eq_true_iff.mp hi
      have h1 : (edgesIn G (fun z => z != w))[i.val]'i.isLt = e := beq_iff_eq.mp heq
      have hv := H'.v_mem ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hHi
      simp only [deleteVertAddEdge, i.isLt, ↓reduceDIte, deleteVert, inducedSubgraph] at hv
      apply Bool.or_eq_true_iff.mpr; left
      apply List.any_eq_true.mpr
      refine ⟨findFin (vertsOf (fun z => z != w)) (G.v ((edgesIn G (fun z => z != w))[i.val]'i.isLt))
                (v_mem_vertsOf_of_edgesIn G _ i),
        mem_finRange _, ?_⟩
      rw [getElem_findFin]
      have hbeq : (G.v ((edgesIn G (fun z => z != w))[i.val]'i.isLt) == G.v e) = true := by
        rw [h1]; exact beq_self_eq_true _
      simp [hbeq, hv]

def liftDeleteVertAddWalk {n m : Nat} {G : Multigraph n m}
    {w x y : Fin n} (hxw : x ≠ w) (hyw : y ≠ w)
    {e1 e2 : Fin m} (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    {H' : Subgraph (deleteVertAddEdge G w x y hxw hyw)}
    {a b : Fin (vertsOf (fun v => v != w)).length} :
    Walk H' a b →
    Walk (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 H')
      ((vertsOf (fun v => v != w))[a.val]'a.isLt)
      ((vertsOf (fun v => v != w))[b.val]'b.isLt)
  | .nil ha =>
    .nil (by
      unfold liftDeleteVertAddSubgraph
      apply Bool.or_eq_true_iff.mpr; left
      exact List.any_eq_true.mpr ⟨a, mem_finRange a, by simp [ha]⟩)
  | @Walk.cons _ _ _ _ a' y' _ i hi hlink rest =>
    let rest' := liftDeleteVertAddWalk hxw hyw hl1 hl2 rest
    if hlt : i.val < (edgesIn G (fun v => v != w)).length then
      have he_mem : (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 H').edges
          ((edgesIn G (fun v => v != w))[i.val]'hlt) = true := by
        unfold liftDeleteVertAddSubgraph
        apply Bool.or_eq_true_iff.mpr; right
        exact List.any_eq_true.mpr ⟨⟨i.val, hlt⟩, mem_finRange _, by simp [hi]⟩
      have hl_old : G.isLink ((edgesIn G (fun v => v != w))[i.val]'hlt)
          ((vertsOf (fun v => v != w))[a'.val]'a'.isLt)
          ((vertsOf (fun v => v != w))[y'.val]'y'.isLt) := by
        have h' : (findFin (vertsOf (fun v => v != w)) (G.u ((edgesIn G (fun v => v != w))[i.val]'hlt))
                    (u_mem_vertsOf_of_edgesIn G _ ⟨i.val, hlt⟩) = a' ∧
                   findFin (vertsOf (fun v => v != w)) (G.v ((edgesIn G (fun v => v != w))[i.val]'hlt))
                    (v_mem_vertsOf_of_edgesIn G _ ⟨i.val, hlt⟩) = y') ∨
                  (findFin (vertsOf (fun v => v != w)) (G.u ((edgesIn G (fun v => v != w))[i.val]'hlt))
                    (u_mem_vertsOf_of_edgesIn G _ ⟨i.val, hlt⟩) = y' ∧
                   findFin (vertsOf (fun v => v != w)) (G.v ((edgesIn G (fun v => v != w))[i.val]'hlt))
                    (v_mem_vertsOf_of_edgesIn G _ ⟨i.val, hlt⟩) = a') := by
          simpa [Multigraph.isLink, deleteVertAddEdge, deleteVert, inducedSubgraph, hlt] using hlink
        cases h' with
        | inl h =>
          have h1 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.1
          have h2 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.2
          rw [getElem_findFin] at h1 h2
          exact Or.inl ⟨h1, h2⟩
        | inr h =>
          have h1 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.1
          have h2 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.2
          rw [getElem_findFin] at h1 h2
          exact Or.inr ⟨h1, h2⟩
      .cons ((edgesIn G (fun v => v != w))[i.val]'hlt) he_mem hl_old rest'
    else
      have hieq : i = deleteVertAddNewEdge G w := by
        apply Fin.ext; simp only [deleteVertAddNewEdge]; have := i.isLt; omega
      have huse : H'.edges (deleteVertAddNewEdge G w) = true := hieq ▸ hi
      have he1_mem : (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 H').edges e1 = true := by
        simp [liftDeleteVertAddSubgraph, huse]
      have he2_mem : (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 H').edges e2 = true := by
        simp [liftDeleteVertAddSubgraph, huse]
      have hlink_xy : (x = (vertsOf (fun v => v != w))[a'.val]'a'.isLt ∧
                       y = (vertsOf (fun v => v != w))[y'.val]'y'.isLt) ∨
                      (x = (vertsOf (fun v => v != w))[y'.val]'y'.isLt ∧
                       y = (vertsOf (fun v => v != w))[a'.val]'a'.isLt) := by
        have h' : (findFin (vertsOf (fun v => v != w)) x (mem_vertsOf_ne hxw) = a' ∧
                   findFin (vertsOf (fun v => v != w)) y (mem_vertsOf_ne hyw) = y') ∨
                  (findFin (vertsOf (fun v => v != w)) x (mem_vertsOf_ne hxw) = y' ∧
                   findFin (vertsOf (fun v => v != w)) y (mem_vertsOf_ne hyw) = a') := by
          simpa [Multigraph.isLink, deleteVertAddEdge, hlt] using hlink
        cases h' with
        | inl h =>
          have h1 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.1
          have h2 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.2
          rw [getElem_findFin] at h1 h2
          exact Or.inl ⟨h1, h2⟩
        | inr h =>
          have h1 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.1
          have h2 := congrArg (fun j : Fin (vertsOf (fun v => v != w)).length => (vertsOf (fun v => v != w))[j.val]'j.isLt) h.2
          rw [getElem_findFin] at h1 h2
          exact Or.inr ⟨h1, h2⟩
      if hdir : x = (vertsOf (fun v => v != w))[a'.val]'a'.isLt ∧
                y = (vertsOf (fun v => v != w))[y'.val]'y'.isLt then
        .cons e1 he1_mem (hdir.1 ▸ isLink_symm hl1)
          (.cons e2 he2_mem (hdir.2 ▸ hl2) rest')
      else
        have hdir' : x = (vertsOf (fun v => v != w))[y'.val]'y'.isLt ∧
                     y = (vertsOf (fun v => v != w))[a'.val]'a'.isLt := by
          cases hlink_xy with
          | inl h => exact absurd h hdir
          | inr h => exact h
        .cons e2 he2_mem (hdir'.2 ▸ isLink_symm hl2)
          (.cons e1 he1_mem (hdir'.1 ▸ hl1) rest')

/-- Lift ANY `k`-Steiner tree packing from `deleteVertAddEdge G w x y` to `G`. -/
theorem deleteVertAddEdge_packing_lift {n m k : Nat} (G : Multigraph n m)
    {w x y : Fin n} (hxw : x ≠ w) (hyw : y ≠ w)
    {e1 e2 : Fin m} (hl1 : G.isLink e1 w x) (hl2 : G.isLink e2 w y)
    (S : Fin n → Bool) (hwS : S w = false)
    (hpack : HasSteinerTreePacking (deleteVertAddEdge G w x y hxw hyw) (deleteVertTerminals w S) k) :
    HasSteinerTreePacking G S k := by
  have ⟨T', htrees, hdisj⟩ := hpack
  apply packing_of_edgeDisjoint_connected (fun i => liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' i))
  · intro i
    have hconn := (htrees i).1
    refine ⟨?_, ?_⟩
    · have ⟨a', ha'⟩ := hconn.1
      refine ⟨(vertsOf (fun v => v != w))[a'.val]'a'.isLt, ?_⟩
      unfold liftDeleteVertAddSubgraph
      apply Bool.or_eq_true_iff.mpr; left
      exact List.any_eq_true.mpr ⟨a', mem_finRange a', by simp [ha']⟩
    · intro a b ha hb
      have hreach : ∀ v, (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' i)).verts v = true →
          ∃ v' : Fin (vertsOf (fun z => z != w)).length, (T' i).verts v' = true ∧
            Nonempty (Walk (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' i)) v
              ((vertsOf (fun z => z != w))[v'.val]'v'.isLt)) := by
        intro v hv
        have hv' := hv
        unfold liftDeleteVertAddSubgraph at hv'
        cases Bool.or_eq_true_iff.mp hv' with
        | inl hU =>
          have ⟨v', _, hv''⟩ := List.any_eq_true.mp hU
          have ⟨hveq, hTv'⟩ := Bool.and_eq_true_iff.mp hv''
          have h1 : (vertsOf (fun z => z != w))[v'.val]'v'.isLt = v := beq_iff_eq.mp hveq
          exact ⟨v', hTv', ⟨h1.symm ▸ .nil hv⟩⟩
        | inr hwv =>
          have ⟨huse, hvw⟩ := Bool.and_eq_true_iff.mp hwv
          have hveq : v = w := beq_iff_eq.mp hvw
          subst v
          have hu := (T' i).u_mem (deleteVertAddNewEdge G w) huse
          simp only [deleteVertAddEdge, deleteVertAddNewEdge, Nat.lt_irrefl, ↓reduceDIte] at hu
          let x' := findFin (vertsOf (fun z => z != w)) x (mem_vertsOf_ne hxw)
          have hx_eq : (vertsOf (fun z => z != w))[x'.val]'x'.isLt = x := getElem_findFin _ _ _
          have he1_mem : (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' i)).edges e1 = true := by
            simp [liftDeleteVertAddSubgraph, huse]
          have hx_in : (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' i)).verts x = true := by
            unfold liftDeleteVertAddSubgraph
            apply Bool.or_eq_true_iff.mpr; left
            exact List.any_eq_true.mpr ⟨x', mem_finRange x', by simp [hx_eq]; exact hu⟩
          exact ⟨x', hu, ⟨hx_eq.symm ▸ .cons e1 he1_mem hl1 (.nil hx_in)⟩⟩
      have ⟨a', ha', ⟨wa⟩⟩ := hreach a ha
      have ⟨b', hb', ⟨wb⟩⟩ := hreach b hb
      have ⟨wab⟩ := hconn.2 a' b' ha' hb'
      exact ⟨wa.append ((liftDeleteVertAddWalk hxw hyw hl1 hl2 wab).append wb.reverse)⟩
  · intro i s hs
    have hsw : s ≠ w := fun h => by rw [h, hwS] at hs; cases hs
    have hmem : s ∈ vertsOf (fun v => v != w) := mem_vertsOf_ne hsw
    let s' := findFin (vertsOf (fun v => v != w)) s hmem
    have hs'_term : deleteVertTerminals w S s' = true := by
      unfold deleteVertTerminals inducedTerminals
      rw [getElem_findFin]; exact hs
    have hs'_mem := (htrees i).2.2 s' hs'_term
    unfold liftDeleteVertAddSubgraph
    apply Bool.or_eq_true_iff.mpr; left
    exact List.any_eq_true.mpr ⟨s', mem_finRange s', by simp [s', getElem_findFin, hs'_mem]⟩
  · intro i j hij e hei
    cases hej : (liftDeleteVertAddSubgraph hxw hyw hl1 hl2 (T' j)).edges e
    · rfl
    · exfalso
      have hnot12 : ∀ idx : Fin (edgesIn G (fun v => v != w)).length,
          (edgesIn G (fun v => v != w))[idx.val]'idx.isLt ≠ e1 ∧
          (edgesIn G (fun v => v != w))[idx.val]'idx.isLt ≠ e2 := by
        intro idx
        have hmem := getElem_mem_list (edgesIn G (fun v => v != w)) idx.val idx.isLt
        have hpred := mem_filter_pred (p := fun e => (G.u e != w) && (G.v e != w)) hmem
        have ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hpred
        constructor
        · intro heq; rw [heq] at hu hv
          cases hl1 with
          | inl h => rw [h.1] at hu; simp at hu
          | inr h => rw [h.2] at hv; simp at hv
        · intro heq; rw [heq] at hu hv
          cases hl2 with
          | inl h => rw [h.1] at hu; simp at hu
          | inr h => rw [h.2] at hv; simp at hv
      unfold liftDeleteVertAddSubgraph at hei hej
      cases Bool.or_eq_true_iff.mp hei with
      | inl hi_new =>
        have ⟨huse_i, h12_i⟩ := Bool.and_eq_true_iff.mp hi_new
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨huse_j, _⟩ := Bool.and_eq_true_iff.mp hj_new
          have := hdisj i j hij (deleteVertAddNewEdge G w) huse_i
          rw [this] at huse_j; cases huse_j
        | inr hj_old =>
          have ⟨idx, _, hidx⟩ := List.any_eq_true.mp hj_old
          have heq : (edgesIn G (fun v => v != w))[idx.val]'idx.isLt = e :=
            beq_iff_eq.mp (Bool.and_eq_true_iff.mp hidx).1
          cases Bool.or_eq_true_iff.mp h12_i with
          | inl h => exact (hnot12 idx).1 (heq.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx).2 (heq.trans (beq_iff_eq.mp h))
      | inr hi_old =>
        have ⟨idx1, _, hidx1⟩ := List.any_eq_true.mp hi_old
        have ⟨heq1, hTi1⟩ := Bool.and_eq_true_iff.mp hidx1
        have h1 : (edgesIn G (fun v => v != w))[idx1.val]'idx1.isLt = e := beq_iff_eq.mp heq1
        cases Bool.or_eq_true_iff.mp hej with
        | inl hj_new =>
          have ⟨_, h12_j⟩ := Bool.and_eq_true_iff.mp hj_new
          cases Bool.or_eq_true_iff.mp h12_j with
          | inl h => exact (hnot12 idx1).1 (h1.trans (beq_iff_eq.mp h))
          | inr h => exact (hnot12 idx1).2 (h1.trans (beq_iff_eq.mp h))
        | inr hj_old =>
          have ⟨idx2, _, hidx2⟩ := List.any_eq_true.mp hj_old
          have ⟨heq2, hTj2⟩ := Bool.and_eq_true_iff.mp hidx2
          have h2 : (edgesIn G (fun v => v != w))[idx2.val]'idx2.isLt = e := beq_iff_eq.mp heq2
          have hidx_eq : idx1 = idx2 :=
            getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) (h1.trans h2.symm)
          subst hidx_eq
          have := hdisj i j hij ⟨idx1.val, Nat.lt_succ_of_lt idx1.isLt⟩ hTi1
          rw [this] at hTj2; cases hTj2

/-! ### 3.7 Shore Contraction (`contractShore`) -/

/-- Vertices outside the contracted shore `A`. -/
def outsideVerts {n : Nat} (A : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter (fun v => !A v)

/-- Surviving edge IDs when contracting shore `A` (all edges not having both endpoints in `A`). -/
def contractEdges {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool) : List (Fin m) :=
  (List.finRange m).filter (fun e => !(A (G.u e) && A (G.v e)))

/-- The contracted vertex representing shore `A`. -/
def contractVertex {n : Nat} (A : Fin n → Bool) : Fin ((outsideVerts A).length + 1) :=
  ⟨(outsideVerts A).length, Nat.lt_succ_self _⟩

/-- Projection `V(G) → V(G / A)` mapping all of `A` to `contractVertex A` and `Aᶜ` bijectively
onto the remaining vertices. -/
def contractProj {n : Nat} (A : Fin n → Bool) (v : Fin n) : Fin ((outsideVerts A).length + 1) :=
  if hv : v ∈ outsideVerts A then
    let i := findFin (outsideVerts A) v hv
    ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  else
    contractVertex A

theorem mem_outsideVerts_iff {n : Nat} (A : Fin n → Bool) (v : Fin n) :
    v ∈ outsideVerts A ↔ A v = false := by
  unfold outsideVerts
  rw [List.mem_filter]
  constructor
  · intro ⟨_, h⟩; cases ha : A v <;> simp_all
  · intro h; exact ⟨mem_finRange v, by simp [h]⟩

theorem contractProj_of_mem {n : Nat} (A : Fin n → Bool) {v : Fin n} (hv : A v = true) :
    contractProj A v = contractVertex A := by
  have hnot : v ∉ outsideVerts A := fun hm => by
    have := (mem_outsideVerts_iff A v).mp hm; rw [hv] at this; cases this
  simp [contractProj, hnot]

theorem contractProj_ne_of_not_mem {n : Nat} (A : Fin n → Bool) {v : Fin n} (hv : A v = false) :
    contractProj A v ≠ contractVertex A := by
  have hm : v ∈ outsideVerts A := (mem_outsideVerts_iff A v).mpr hv
  simp only [contractProj, hm, ↓reduceDIte]
  intro heq
  have hval := congrArg Fin.val heq
  simp only [contractVertex] at hval
  have := (findFin (outsideVerts A) v hm).isLt
  omega

theorem contractProj_eq_vertex_iff {n : Nat} (A : Fin n → Bool) (v : Fin n) :
    contractProj A v = contractVertex A ↔ A v = true := by
  cases hAv : A v
  · exact ⟨fun h => absurd h (contractProj_ne_of_not_mem A hAv), fun h => by cases h⟩
  · exact ⟨fun _ => rfl, fun _ => contractProj_of_mem A hAv⟩

theorem noDup_outsideVerts {n : Nat} (A : Fin n → Bool) : NoDup (outsideVerts A) :=
  noDup_filter _ (noDup_finRange n)

theorem contractProj_outside_getElem {n : Nat} (A : Fin n → Bool) (i : Fin (outsideVerts A).length) :
    contractProj A ((outsideVerts A)[i.val]'i.isLt) = ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  have hm := getElem_mem_list (outsideVerts A) i.val i.isLt
  simp only [contractProj, hm, ↓reduceDIte, findFin_getElem_of_noDup (noDup_outsideVerts A)]

theorem contractProj_inj_outside {n : Nat} (A : Fin n → Bool) {v1 v2 : Fin n}
    (h1 : A v1 = false) (h2 : A v2 = false) (heq : contractProj A v1 = contractProj A v2) :
    v1 = v2 := by
  have hm1 := (mem_outsideVerts_iff A v1).mpr h1
  have hm2 := (mem_outsideVerts_iff A v2).mpr h2
  simp only [contractProj, hm1, hm2, ↓reduceDIte] at heq
  have hval : (findFin (outsideVerts A) v1 hm1).val = (findFin (outsideVerts A) v2 hm2).val :=
    congrArg (fun z : Fin ((outsideVerts A).length + 1) => z.val) heq
  have hidx : findFin (outsideVerts A) v1 hm1 = findFin (outsideVerts A) v2 hm2 := Fin.ext hval
  have hget := congrArg (fun j : Fin (outsideVerts A).length => (outsideVerts A)[j.val]'j.isLt) hidx
  rwa [getElem_findFin, getElem_findFin] at hget

/-- Multigraph `G / A` obtained by contracting shore `A` into a single vertex `contractVertex A`. -/
def contractShore {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool) :
    Multigraph ((outsideVerts A).length + 1) (contractEdges G A).length where
  u := fun i => contractProj A (G.u ((contractEdges G A)[i.val]'i.isLt))
  v := fun i => contractProj A (G.v ((contractEdges G A)[i.val]'i.isLt))

/-- Injection of surviving edge IDs of `contractShore G A` back into `Fin m`. -/
def contractEdgeMap {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (i : Fin (contractEdges G A).length) : Fin m :=
  (contractEdges G A)[i.val]'i.isLt

theorem contractEdgeMap_inj {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    {i j : Fin (contractEdges G A).length}
    (h : contractEdgeMap G A i = contractEdgeMap G A j) : i = j :=
  getElem_inj_of_noDup (noDup_filter _ (noDup_finRange m)) h

theorem contractEdgeMap_mem {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (i : Fin (contractEdges G A).length) :
    !(A (G.u (contractEdgeMap G A i)) && A (G.v (contractEdgeMap G A i))) = true :=
  mem_filter_pred (p := fun e => !(A (G.u e) && A (G.v e)))
    (getElem_mem_list (contractEdges G A) i.val i.isLt)

theorem contractEdgeMap_surj {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    {e : Fin m} (he : !(A (G.u e) && A (G.v e)) = true) :
    ∃ i : Fin (contractEdges G A).length, contractEdgeMap G A i = e :=
  exists_fin_getElem_of_mem (List.mem_filter.mpr ⟨mem_finRange e, he⟩)

/-- Exact cut-size identity for `contractShore G A`. -/
theorem contractShore_cutSize {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (Y : Fin ((outsideVerts A).length + 1) → Bool) :
    (contractShore G A).cutSize Y = G.cutSize (fun v => Y (contractProj A v)) := by
  unfold Multigraph.cutSize contractShore Multigraph.crosses
  rw [countP_finRange_getElem
    (fun e => Y (contractProj A (G.u e)) != Y (contractProj A (G.v e))) (contractEdges G A)]
  unfold contractEdges
  apply countP_filter_of_imp
  intro e he
  have h1 : A (G.u e) = true ∧ A (G.v e) = true := by
    cases hu : A (G.u e) <;> cases hv : A (G.v e) <;> simp_all
  rw [contractProj_of_mem A h1.1, contractProj_of_mem A h1.2]
  simp

/-- Terminal set on `G / A`: a vertex `v'` is a terminal iff some terminal of `G` projects to `v'`. -/
def contractTerminals {n : Nat} (A S : Fin n → Bool) : Fin ((outsideVerts A).length + 1) → Bool :=
  fun v' =>
    if h : v'.val < (outsideVerts A).length then
      S ((outsideVerts A)[v'.val]'h)
    else
      (List.finRange n).any (fun v => A v && S v)

theorem contractTerminals_iff {n : Nat} (A S : Fin n → Bool)
    (v' : Fin ((outsideVerts A).length + 1)) :
    contractTerminals A S v' = true ↔ ∃ v : Fin n, contractProj A v = v' ∧ S v = true := by
  unfold contractTerminals
  by_cases h : v'.val < (outsideVerts A).length
  · simp only [h, ↓reduceDIte]
    constructor
    · intro hS
      refine ⟨(outsideVerts A)[v'.val]'h, ?_, hS⟩
      rw [contractProj_outside_getElem A ⟨v'.val, h⟩]
    · intro ⟨v, hproj, hSv⟩
      cases hAv : A v
      · have h2 := contractProj_outside_getElem A ⟨v'.val, h⟩
        have hAv' : A ((outsideVerts A)[v'.val]'h) = false :=
          (mem_outsideVerts_iff A _).mp (getElem_mem_list (outsideVerts A) v'.val h)
        have heq : v = (outsideVerts A)[v'.val]'h :=
          contractProj_inj_outside A hAv hAv' (hproj.trans h2.symm)
        exact heq ▸ hSv
      · rw [contractProj_of_mem A hAv] at hproj
        have hval := congrArg Fin.val hproj
        simp only [contractVertex] at hval
        omega
  · simp only [h, ↓reduceDIte, List.any_eq_true, Bool.and_eq_true]
    have hv' : v' = contractVertex A := by
      apply Fin.ext; simp only [contractVertex]; have := v'.isLt; omega
    subst hv'
    constructor
    · intro ⟨v, _, hAv, hSv⟩
      exact ⟨v, contractProj_of_mem A hAv, hSv⟩
    · intro ⟨v, hproj, hSv⟩
      cases hAv : A v
      · exact absurd hproj (contractProj_ne_of_not_mem A hAv)
      · exact ⟨v, mem_finRange v, hAv, hSv⟩

theorem contractShore_nonempty {n : Nat} (A S : Fin n → Bool) (hS : NonemptySet S) :
    NonemptySet (contractTerminals A S) := by
  have ⟨s, hs⟩ := hS
  exact ⟨contractProj A s, (contractTerminals_iff A S _).mpr ⟨s, rfl, hs⟩⟩

theorem contractShore_termEdgeConn {n m : Nat} (G : Multigraph n m)
    (A S : Fin n → Bool) (L : Nat)
    (hconn : TermEdgeConnAtLeast G S L) :
    TermEdgeConnAtLeast (contractShore G A) (contractTerminals A S) L := by
  intro Y ⟨⟨s', hs', hYs'⟩, ⟨t', ht', hYt'⟩⟩
  rw [contractShore_cutSize G A Y]
  have ⟨s, hs1, hs2⟩ := (contractTerminals_iff A S s').mp hs'
  have ⟨t, ht1, ht2⟩ := (contractTerminals_iff A S t').mp ht'
  apply hconn
  exact ⟨⟨s, hs2, by dsimp only; rw [hs1]; exact hYs'⟩,
         ⟨t, ht2, by dsimp only; rw [ht1]; exact hYt'⟩⟩

theorem contractShore_size_lt {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (hcard : 2 ≤ setCard A) :
    (outsideVerts A).length + 1 < n ∧ (contractEdges G A).length ≤ m := by
  have hlen : (outsideVerts A).length = setCard (setCompl A) :=
    length_filter_eq_countP (setCompl A) (List.finRange n)
  have hcompl := setCard_compl A
  have hed : (contractEdges G A).length ≤ m := by
    unfold contractEdges
    rw [length_filter_eq_countP]
    simpa [length_finRange] using
      countP_le_length (fun e => !(A (G.u e) && A (G.v e))) (List.finRange m)
  exact ⟨by omega, hed⟩

theorem contractShore_loopless {n m : Nat} {G : Multigraph n m} (A : Fin n → Bool)
    (hloopless : ∀ e : Fin m, G.isLoop e = false) :
    ∀ i : Fin (contractEdges G A).length, (contractShore G A).isLoop i = false := by
  intro i
  unfold Multigraph.isLoop contractShore
  let e := (contractEdges G A)[i.val]'i.isLt
  have hnotboth : !(A (G.u e) && A (G.v e)) = true := contractEdgeMap_mem G A i
  cases h : (contractProj A (G.u e) == contractProj A (G.v e))
  · rfl
  · exfalso
    have heq := beq_iff_eq.mp h
    cases hu : A (G.u e)
    · cases hv : A (G.v e)
      · have hne := hloopless e
        unfold Multigraph.isLoop at hne
        have huv := contractProj_inj_outside A hu hv heq
        rw [huv, beq_self_eq_true] at hne; cases hne
      · rw [contractProj_of_mem A hv] at heq
        exact contractProj_ne_of_not_mem A hu heq
    · cases hv : A (G.v e)
      · rw [contractProj_of_mem A hu] at heq
        exact contractProj_ne_of_not_mem A hv heq.symm
      · simp [hu, hv] at hnotboth

theorem contractShore_cutDeg_vertex {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool) :
    cutDeg (contractShore G A) (contractVertex A) = G.cutSize A := by
  unfold cutDeg
  rw [contractShore_cutSize]
  apply cutSize_congr
  intro v
  cases hAv : A v
  · cases h : (contractProj A v == contractVertex A)
    · rfl
    · exact absurd (beq_iff_eq.mp h) (contractProj_ne_of_not_mem A hAv)
  · rw [contractProj_of_mem A hAv, beq_self_eq_true]

theorem contractShore_incident_vertex_iff {n m : Nat} (G : Multigraph n m) (A : Fin n → Bool)
    (i : Fin (contractEdges G A).length) :
    isIncident (contractShore G A) (contractVertex A) i = true ↔
      G.crosses A (contractEdgeMap G A i) = true := by
  unfold isIncident contractShore Multigraph.crosses contractEdgeMap
  dsimp only
  have hnotboth := contractEdgeMap_mem G A i
  unfold contractEdgeMap at hnotboth
  cases hu : A (G.u ((contractEdges G A)[i.val]'i.isLt)) <;>
    cases hv : A (G.v ((contractEdges G A)[i.val]'i.isLt))
  · have hnu : (contractProj A (G.u ((contractEdges G A)[i.val]'i.isLt)) == contractVertex A) = false := by
      cases h : (contractProj A (G.u ((contractEdges G A)[i.val]'i.isLt)) == contractVertex A)
      · rfl
      · exact absurd (beq_iff_eq.mp h) (contractProj_ne_of_not_mem A hu)
    have hnv : (contractProj A (G.v ((contractEdges G A)[i.val]'i.isLt)) == contractVertex A) = false := by
      cases h : (contractProj A (G.v ((contractEdges G A)[i.val]'i.isLt)) == contractVertex A)
      · rfl
      · exact absurd (beq_iff_eq.mp h) (contractProj_ne_of_not_mem A hv)
    simp [hnu, hnv]
  · rw [contractProj_of_mem A hv, beq_self_eq_true]; simp
  · rw [contractProj_of_mem A hu, beq_self_eq_true]; simp
  · simp [hu, hv] at hnotboth

end Kriesell
