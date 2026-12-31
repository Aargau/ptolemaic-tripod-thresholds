/-!
# Ptolemaic, CAT(0) Berg–Nikolaev, Copositive, and Tripod Foundations
(Zero-Import Lean 4 v4.37.1 over `Init`)

Formalizes:
1. Exact rational finite sums (`sumFin`), symmetric pseudometrics (`IsPseudometric`),
   4-point Ptolemy inequality (`IsPtolemaic`), 4-point CAT(0) Berg–Nikolaev squared-diagonal
   inequality (`IsBergNikolaev`), and Zhou's continuous copositive normalization (`IsMassAdmissible`).
2. Weighted graph pairing `graphScore k W d` and 3-leaf tripod pseudometrics (`tripodMetric`,
   `IsNormalizedTripod`).
3. Universal 2-tip and 3-tip mass-test theorems (`mass_test_two_any`, `mass_test_three_any`,
   `tripod_sorted_bound`, `tripod_coloring_bound`), proving from `IsMassAdmissible` alone that
   every normalized tripod pseudometric obeys Winters's closed-form ceiling `U(x, y, z)`.
-/

namespace PtolemaicTripodThresholds

/-- Finite sum `∑_{i < k} f(i)` over `Fin k → Rat`. -/
def sumFin : (k : Nat) → (Fin k → Rat) → Rat
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

/-- A finite symmetric pseudometric on `Fin k` over `Rat`. -/
def IsPseudometric (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  (∀ i, d i i = 0) ∧
  (∀ i j, 0 ≤ d i j) ∧
  (∀ i j, d i j = d j i) ∧
  (∀ i j m, d i m ≤ d i j + d j m)

/-- Four-point Ptolemy inequality across all ordered quadruples in `Fin k`. -/
def IsPtolemaic (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ a b c e : Fin k, d a c * d b e ≤ d a b * d c e + d a e * d b c

/-- Four-point CAT(0) Berg–Nikolaev short-diagonal inequality across all ordered 4-cycles `(a, b, c, e)` in `Fin k`:
`d(a, c)^2 + d(b, e)^2 ≤ d(a, b)^2 + d(b, c)^2 + d(c, e)^2 + d(e, a)^2`. -/
def IsBergNikolaev (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ a b c e : Fin k,
    d a c * d a c + d b e * d b e ≤
      d a b * d a b + d b c * d b c + d c e * d c e + d e a * d e a

/-- Zhou's quadratic capacity normalization `Z(d) ≤ 1`, written homogeneously for all `u ≥ 0` as
`2 ∑_{i, j} u_i u_j d(i, j) ≤ (∑_i u_i)^2` (equivalently `1 1ᵀ - 2 D ∈ COP_k`). -/
def IsMassAdmissible (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∀ u : Fin k → Rat, (∀ i, 0 ≤ u i) →
    2 * sumFin k (fun i => sumFin k (fun j => u i * u j * d i j)) ≤
      (sumFin k u) * (sumFin k u)

/-- Full Ptolemaic + copositive admissibility (`B_PZ` feasible domain over `Rat`). -/
def IsAdmissible (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  IsPseudometric k d ∧ IsPtolemaic k d ∧ IsMassAdmissible k d

/-- Symmetric edge-weight pairing `W : d = (1/2) ∑_{i, j} W(i, j) d(i, j) = ∑_{i < j} W_{ij} d_{ij}`. -/
def graphScore (k : Nat) (W d : Fin k → Fin k → Rat) : Rat :=
  (sumFin k (fun i => sumFin k (fun j => W i j * d i j))) / 2

/-- Tripod pseudometric induced by 3-coloring `c : Fin k → Fin 3` and arm lengths `α : Fin 3 → Rat`. -/
def tripodMetric (k : Nat) (c : Fin k → Fin 3) (α : Fin 3 → Rat) (i j : Fin k) : Rat :=
  if c i = c j then 0 else α (c i) + α (c j)

/-- Predicate that `d` is a normalized 3-leaf tripod pseudometric on `Fin k`. -/
def IsNormalizedTripod (k : Nat) (d : Fin k → Fin k → Rat) : Prop :=
  ∃ (c : Fin k → Fin 3) (α : Fin 3 → Rat),
    (∀ r : Fin 3, 0 ≤ α r) ∧
    (∀ i j : Fin k, d i j = tripodMetric k c α i j) ∧
    IsMassAdmissible k d

/-- Squares over `Rat` are nonnegative. -/
theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hn hn
    grind

/-- Product of two nonnegative rationals is nonnegative. -/
theorem rat_mul_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  Rat.mul_nonneg hx hy

/-- If `P * x ≤ P * C` and `0 < P`, then `x ≤ C`. -/
theorem le_of_mul_le_mul_pos_left {P x C : Rat} (hP : 0 < P) (h : P * x ≤ P * C) : x ≤ C := by
  apply Classical.byContradiction
  intro hnot
  have hdiff : 0 < x - C := by grind
  have hprod : 0 < P * (x - C) := Rat.mul_pos hP hdiff
  grind

/-! ## Finite Sum Expansions and Linear Identities for `sumFin` -/

theorem sumFin6_eq (f : Fin 6 → Rat) :
    sumFin 6 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
                 f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  dsimp [sumFin]
  grind

theorem sumFin7_eq (f : Fin 7 → Rat) :
    sumFin 7 f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
                 f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ := by
  dsimp [sumFin]
  grind

theorem sumFin_zero (k : Nat) : sumFin k (fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    grind

theorem sumFin_nonneg (k : Nat) (f : Fin k → Rat) (hf : ∀ i, 0 ≤ f i) : 0 ≤ sumFin k f := by
  induction k with
  | zero => dsimp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f ⟨i.val, by omega⟩) (fun i => hf ⟨i.val, by omega⟩)
    have h2 := hf ⟨k, by omega⟩
    grind

theorem exists_pos_of_sumFin_pos (k : Nat) (f : Fin k → Rat) (h : 0 < sumFin k f) :
    ∃ i : Fin k, 0 < f i := by
  apply Classical.byContradiction
  intro hnot
  have hle : ∀ i, 0 ≤ -f i := by
    intro i
    apply Classical.byContradiction
    intro hi
    apply hnot
    exact ⟨i, by grind⟩
  induction k with
  | zero => dsimp [sumFin] at h; grind
  | succ k ih =>
    simp only [sumFin] at h
    have hlast : f ⟨k, by omega⟩ ≤ 0 := by
      have := hle ⟨k, by omega⟩; grind
    have hprev : 0 < sumFin k (fun i => f ⟨i.val, by omega⟩) := by grind
    exact ih (fun i => f ⟨i.val, by omega⟩) hprev
      (fun ⟨i, hi⟩ => hnot ⟨⟨i.val, by omega⟩, hi⟩)
      (fun i => hle ⟨i.val, by omega⟩)

theorem sumFin_add (k : Nat) (f g : Fin k → Rat) :
    sumFin k (fun i => f i + g i) = sumFin k f + sumFin k g := by
  induction k with
  | zero => dsimp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
    grind

theorem sumFin_mul_left (k : Nat) (c : Rat) (f : Fin k → Rat) :
    sumFin k (fun i => c * f i) = c * sumFin k f := by
  induction k with
  | zero => dsimp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩)
    grind

theorem sumFin_mul_right (k : Nat) (f : Fin k → Rat) (c : Rat) :
    sumFin k (fun i => f i * c) = sumFin k f * c := by
  induction k with
  | zero => dsimp [sumFin]; grind
  | succ k ih =>
    simp only [sumFin]
    have h := ih (fun i => f ⟨i.val, by omega⟩)
    grind

theorem sumFin_delta_one (k : Nat) (v : Fin k) :
    sumFin k (fun i => if i = v then (1 : Rat) else 0) = 1 := by
  induction k with
  | zero => exact Fin.elim0 v
  | succ k ih =>
    simp only [sumFin]
    by_cases hv : v.val = k
    · have hveq : (⟨k, by omega⟩ : Fin (k + 1)) = v := by
        cases v; simp at hv; subst hv; rfl
      have hsub : sumFin k (fun i : Fin k => if (⟨i.val, by omega⟩ : Fin (k + 1)) = v then (1 : Rat) else 0) =
                  sumFin k (fun _ => 0) := by
        congr 1; funext i
        have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ v := by
          intro heq
          have : i.val = v.val := congrArg Fin.val heq
          omega
        simp [hne]
      rw [hsub, sumFin_zero]
      simp [hveq]
      grind
    · have hvlt : v.val < k := by omega
      let v' : Fin k := ⟨v.val, hvlt⟩
      have hsub : sumFin k (fun i : Fin k => if (⟨i.val, by omega⟩ : Fin (k + 1)) = v then (1 : Rat) else 0) =
                  sumFin k (fun i : Fin k => if i = v' then (1 : Rat) else 0) := by
        congr 1; funext i
        by_cases hi : i = v'
        · subst hi
          have heq : (⟨v'.val, by omega⟩ : Fin (k + 1)) = v := by
            cases v; rfl
          simp [heq]
        · have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ v := by
            intro heq
            apply hi
            cases i; cases v
            simp at heq
            subst heq; rfl
          simp [hi, hne]
      have hlast : (⟨k, by omega⟩ : Fin (k + 1)) ≠ v := by
        intro heq
        have : k = v.val := congrArg Fin.val heq
        omega
      rw [hsub, ih v']
      simp [hlast]
      grind

theorem sumFin_delta_eval (k : Nat) (v : Fin k) (f : Fin k → Rat) :
    sumFin k (fun i => (if i = v then (1 : Rat) else 0) * f i) = f v := by
  have hcongr : (fun i : Fin k => (if i = v then (1 : Rat) else 0) * f i) =
                (fun i : Fin k => f v * (if i = v then (1 : Rat) else 0)) := by
    funext i
    by_cases h : i = v
    · subst h; simp
    · simp [h]
  rw [hcongr, sumFin_mul_left, sumFin_delta_one]
  grind

/-! ## Universal 2-Site and 3-Site Mass Tests -/

theorem mass_test_two_any (k : Nat) (d : Fin k → Fin k → Rat)
    (hDiag : ∀ i, d i i = 0) (hSym : ∀ i j, d i j = d j i) (hMass : IsMassAdmissible k d)
    (v0 v1 : Fin k) : d v0 v1 ≤ 1 := by
  let e0 : Fin k → Rat := fun i => if i = v0 then 1 else 0
  let e1 : Fin k → Rat := fun i => if i = v1 then 1 else 0
  let u : Fin k → Rat := fun i => e0 i + e1 i
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i; dsimp [u, e0, e1]; split <;> split <;> grind
  have hBound := hMass u hu_nonneg
  have hSumU : sumFin k u = 2 := by
    dsimp [u]
    rw [sumFin_add, sumFin_delta_one, sumFin_delta_one]
    grind
  have hInner : ∀ i : Fin k, sumFin k (fun j => u i * u j * d i j) = u i * (d i v0 + d i v1) := by
    intro i
    have hc : (fun j : Fin k => u i * u j * d i j) =
              (fun j : Fin k => u i * (e0 j * d i j + e1 j * d i j)) := by
      funext j; dsimp [u]; grind
    rw [hc, sumFin_mul_left, sumFin_add, sumFin_delta_eval, sumFin_delta_eval]
  have hOuter : sumFin k (fun i => sumFin k (fun j => u i * u j * d i j)) = 2 * d v0 v1 := by
    have hc : (fun i : Fin k => sumFin k (fun j => u i * u j * d i j)) =
              (fun i : Fin k => e0 i * (d i v0 + d i v1) + e1 i * (d i v0 + d i v1)) := by
      funext i; rw [hInner i]; dsimp [u]; grind
    rw [hc, sumFin_add, sumFin_delta_eval, sumFin_delta_eval, hDiag v0, hDiag v1, hSym v1 v0]
    grind
  rw [hOuter, hSumU] at hBound
  grind

theorem mass_test_three_any (k : Nat) (d : Fin k → Fin k → Rat)
    (hDiag : ∀ i, d i i = 0) (hSym : ∀ i j, d i j = d j i) (hMass : IsMassAdmissible k d)
    (v0 v1 v2 : Fin k) (m0 m1 m2 : Rat) (hm0 : 0 ≤ m0) (hm1 : 0 ≤ m1) (hm2 : 0 ≤ m2) :
    4 * (m0 * m1 * d v0 v1 + m0 * m2 * d v0 v2 + m1 * m2 * d v1 v2) ≤
      (m0 + m1 + m2) * (m0 + m1 + m2) := by
  let e0 : Fin k → Rat := fun i => if i = v0 then 1 else 0
  let e1 : Fin k → Rat := fun i => if i = v1 then 1 else 0
  let e2 : Fin k → Rat := fun i => if i = v2 then 1 else 0
  let u : Fin k → Rat := fun i => (m0 * e0 i + m1 * e1 i) + m2 * e2 i
  have hu_nonneg : ∀ i, 0 ≤ u i := by
    intro i; dsimp [u, e0, e1, e2]
    split <;> split <;> split <;> grind
  have hBound := hMass u hu_nonneg
  have hSumU : sumFin k u = m0 + m1 + m2 := by
    dsimp [u]
    rw [sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        sumFin_delta_one, sumFin_delta_one, sumFin_delta_one]
    grind
  have hInner : ∀ i : Fin k,
      sumFin k (fun j => u i * u j * d i j) =
        u i * (m0 * d i v0 + m1 * d i v1 + m2 * d i v2) := by
    intro i
    have hc : (fun j : Fin k => u i * u j * d i j) =
              (fun j : Fin k => u i * ((m0 * (e0 j * d i j) + m1 * (e1 j * d i j)) + m2 * (e2 j * d i j))) := by
      funext j; dsimp [u]; grind
    rw [hc, sumFin_mul_left, sumFin_add, sumFin_add,
        sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        sumFin_delta_eval, sumFin_delta_eval, sumFin_delta_eval]
  have OuterEq :
      sumFin k (fun i => sumFin k (fun j => u i * u j * d i j)) =
        2 * (m0 * m1 * d v0 v1 + m0 * m2 * d v0 v2 + m1 * m2 * d v1 v2) := by
    have hc : (fun i : Fin k => sumFin k (fun j => u i * u j * d i j)) =
              (fun i : Fin k =>
                (m0 * (e0 i * (m0 * d i v0 + m1 * d i v1 + m2 * d i v2)) +
                 m1 * (e1 i * (m0 * d i v0 + m1 * d i v1 + m2 * d i v2))) +
                 m2 * (e2 i * (m0 * d i v0 + m1 * d i v1 + m2 * d i v2))) := by
      funext i; rw [hInner i]; dsimp [u]; grind
    rw [hc, sumFin_add, sumFin_add, sumFin_mul_left, sumFin_mul_left, sumFin_mul_left,
        sumFin_delta_eval, sumFin_delta_eval, sumFin_delta_eval,
        hDiag v0, hDiag v1, hDiag v2, hSym v1 v0, hSym v2 v0, hSym v2 v1]
    grind
  rw [OuterEq, hSumU] at hBound
  grind

/-! ## Universal Winters `U(x, y, z)` Bound on Any Tripod Coloring -/

theorem tripod_sorted_bound
    (a b c da db dc C : Rat)
    (hc0 : 0 ≤ c) (_hcb : c ≤ b) (_hba : b ≤ a) (hb_pos : 0 < b)
    (_hda : 0 ≤ da) (_hdb : 0 ≤ db) (hdc : 0 ≤ dc)
    (hMass3 : ∀ m0 m1 m2 : Rat, 0 ≤ m0 → 0 ≤ m1 → 0 ≤ m2 →
      4 * (m0 * m1 * da + m0 * m2 * db + m1 * m2 * dc) ≤ (m0 + m1 + m2) * (m0 + m1 + m2))
    (hIntCeil : 0 < c ∧ a * b < (a + b) * c →
      (a * b + b * c + c * a) * (a * b + b * c + c * a) ≤ 4 * a * b * c * C)
    (hBndCeil : ¬(0 < c ∧ a * b < (a + b) * c) → a + b ≤ C) :
    a * da + b * db + c * dc ≤ C := by
  have ha_pos : 0 < a := by grind
  by_cases hInt : 0 < c ∧ a * b < (a + b) * c
  · have hc_pos : 0 < c := hInt.1
    have hm0 : 0 ≤ a * b := Rat.mul_nonneg (by grind) (by grind)
    have hm1 : 0 ≤ a * c := Rat.mul_nonneg (by grind) hc0
    have hm2 : 0 ≤ b * c := Rat.mul_nonneg (by grind) hc0
    have hTest := hMass3 (a * b) (a * c) (b * c) hm0 hm1 hm2
    have hCeil := hIntCeil hInt
    have hP : 0 < 4 * a * b * c := by
      have hab : 0 < a * b := Rat.mul_pos ha_pos hb_pos
      have h4ab : 0 < 4 * (a * b) := Rat.mul_pos (by grind) hab
      have hprod : 0 < (4 * (a * b)) * c := Rat.mul_pos h4ab hc_pos
      grind
    apply le_of_mul_le_mul_pos_left hP
    have hId : (4 * a * b * c) * (a * da + b * db + c * dc) =
               4 * ((a * b) * (a * c) * da + (a * b) * (b * c) * db + (a * c) * (b * c) * dc) := by
      grind
    grind
  · have habc_le : (a + b) * c ≤ a * b := by
      by_cases hc_pos : 0 < c
      · grind
      · have hc_eq : c = 0 := by grind
        subst hc_eq
        have : 0 ≤ a * b := Rat.mul_nonneg (by grind) (by grind)
        grind
    have hTest := hMass3 (a + b) a b (by grind) (by grind) (by grind)
    have hCeil := hBndCeil hInt
    have hP : 0 < 4 * (a + b) := Rat.mul_pos (by grind) (by grind)
    apply le_of_mul_le_mul_pos_left hP
    have hExtra : 0 ≤ (a * b - (a + b) * c) * dc := Rat.mul_nonneg (by grind) hdc
    have hStep : (4 * (a + b)) * (a * da + b * db + c * dc) + 4 * ((a * b - (a + b) * c) * dc) =
                 4 * ((a + b) * a * da + (a + b) * b * db + a * b * dc) := by
      grind
    have hRhs : ((a + b) + a + b) * ((a + b) + a + b) = (4 * (a + b)) * (a + b) := by
      grind
    have hMulCeil : (4 * (a + b)) * (a + b) ≤ (4 * (a + b)) * C := by
      have hdiff : 0 ≤ C - (a + b) := by grind
      have hprod : 0 ≤ (4 * (a + b)) * (C - (a + b)) := Rat.mul_nonneg (by grind) hdiff
      grind
    grind

/-- Cross-weight between colors `r` and `s` (`r ≠ s`) under coloring `c : Fin k → Fin 3`. -/
def crossWeight (k : Nat) (W : Fin k → Fin k → Rat) (c : Fin k → Fin 3) (r s : Fin 3) : Rat :=
  (sumFin k (fun i => sumFin k (fun j =>
    if (c i = r ∧ c j = s) ∨ (c i = s ∧ c j = r) then W i j else 0))) / 2

theorem crossWeight_nonneg (k : Nat) (W : Fin k → Fin k → Rat) (hW : ∀ i j, 0 ≤ W i j)
    (c : Fin k → Fin 3) (r s : Fin 3) : 0 ≤ crossWeight k W c r s := by
  dsimp [crossWeight]
  have hsum : 0 ≤ sumFin k (fun i => sumFin k (fun j =>
      if (c i = r ∧ c j = s) ∨ (c i = s ∧ c j = r) then W i j else 0)) := by
    apply sumFin_nonneg; intro i; apply sumFin_nonneg; intro j
    split
    · exact hW i j
    · grind
  grind

theorem occupied_of_crossWeight_pos (k : Nat) (W : Fin k → Fin k → Rat)
    (c : Fin k → Fin 3) (r s : Fin 3) (hpos : 0 < crossWeight k W c r s) :
    (∃ vr : Fin k, c vr = r) ∧ (∃ vs : Fin k, c vs = s) := by
  dsimp [crossWeight] at hpos
  have hsum : 0 < sumFin k (fun i => sumFin k (fun j =>
      if (c i = r ∧ c j = s) ∨ (c i = s ∧ c j = r) then W i j else 0)) := by grind
  obtain ⟨i, hi⟩ := exists_pos_of_sumFin_pos k _ hsum
  obtain ⟨j, hj⟩ := exists_pos_of_sumFin_pos k _ hi
  split at hj
  · next hcond =>
    cases hcond with
    | inl h1 => exact ⟨⟨i, h1.1⟩, ⟨j, h1.2⟩⟩
    | inr h2 => exact ⟨⟨j, h2.2⟩, ⟨i, h2.1⟩⟩
  · grind

theorem tripod_graphScore_decomp (k : Nat) (W d : Fin k → Fin k → Rat)
    (c : Fin k → Fin 3) (α : Fin 3 → Rat)
    (hd : ∀ i j, d i j = tripodMetric k c α i j) :
    graphScore k W d =
      crossWeight k W c 0 1 * (α 0 + α 1) +
      crossWeight k W c 0 2 * (α 0 + α 2) +
      crossWeight k W c 1 2 * (α 1 + α 2) := by
  have hpt : ∀ i j : Fin k,
      W i j * d i j =
        (if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then W i j else 0) * (α 0 + α 1) +
        (if (c i = 0 ∧ c j = 2) ∨ (c i = 2 ∧ c j = 0) then W i j else 0) * (α 0 + α 2) +
        (if (c i = 1 ∧ c j = 2) ∨ (c i = 2 ∧ c j = 1) then W i j else 0) * (α 1 + α 2) := by
    intro i j
    rw [hd i j]
    dsimp [tripodMetric]
    have hci : c i = 0 ∨ c i = 1 ∨ c i = 2 := by
      rcases c i with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hcj : c j = 0 ∨ c j = 1 ∨ c j = 2 := by
      rcases c j with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hci with hi | hi | hi <;> rcases hcj with hj | hj | hj <;> simp [hi, hj] <;> grind
  dsimp [graphScore, crossWeight]
  have hInner : ∀ i : Fin k,
      sumFin k (fun j => W i j * d i j) =
        sumFin k (fun j => if (c i = 0 ∧ c j = 1) ∨ (c i = 1 ∧ c j = 0) then W i j else 0) * (α 0 + α 1) +
        sumFin k (fun j => if (c i = 0 ∧ c j = 2) ∨ (c i = 2 ∧ c j = 0) then W i j else 0) * (α 0 + α 2) +
        sumFin k (fun j => if (c i = 1 ∧ c j = 2) ∨ (c i = 2 ∧ c j = 1) then W i j else 0) * (α 1 + α 2) := by
    intro i
    have hc : (fun j : Fin k => W i j * d i j) = _ := funext (hpt i)
    rw [hc, sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
  have hc2 : (fun i : Fin k => sumFin k (fun j => W i j * d i j)) = _ := funext hInner
  rw [hc2, sumFin_add, sumFin_add, sumFin_mul_right, sumFin_mul_right, sumFin_mul_right]
  grind

/-- Sorted ceiling predicate for `a ≥ b ≥ c ≥ 0`. -/
def wintersSortedOK (a b c C : Rat) : Prop :=
  c ≤ b ∧ b ≤ a →
    (0 < c ∧ a * b < (a + b) * c →
      (a * b + b * c + c * a) * (a * b + b * c + c * a) ≤ 4 * a * b * c * C) ∧
    (¬(0 < c ∧ a * b < (a + b) * c) → a + b ≤ C)

/-- Decidable permutation-free ceiling predicate for unsorted cross-weights `(x, y, z)`. -/
def wintersTripleOK (x y z C : Rat) : Prop :=
  0 ≤ C ∧ x ≤ C ∧ y ≤ C ∧ z ≤ C ∧
  wintersSortedOK x y z C ∧ wintersSortedOK x z y C ∧
  wintersSortedOK y x z C ∧ wintersSortedOK y z x C ∧
  wintersSortedOK z x y C ∧ wintersSortedOK z y x C

/-- **Universal Tripod Coloring Bound (`tripod_coloring_bound`):**
For ANY `k : Nat`, ANY nonnegative edge weights `W`, ANY normalized tripod `d` with coloring `c`
and arm lengths `α ≥ 0`, if `wintersTripleOK w01 w02 w12 C` holds, then `graphScore k W d ≤ C`. -/
theorem tripod_coloring_bound (k : Nat) (W d : Fin k → Fin k → Rat)
    (hW : ∀ i j, 0 ≤ W i j)
    (c : Fin k → Fin 3) (α : Fin 3 → Rat)
    (hα : ∀ r : Fin 3, 0 ≤ α r)
    (hd : ∀ i j, d i j = tripodMetric k c α i j)
    (hMass : IsMassAdmissible k d)
    (C : Rat)
    (hOK : wintersTripleOK (crossWeight k W c 0 1) (crossWeight k W c 0 2) (crossWeight k W c 1 2) C) :
    graphScore k W d ≤ C := by
  have hDiag : ∀ i, d i i = 0 := by intro i; rw [hd i i]; simp [tripodMetric]
  have hSym : ∀ i j, d i j = d j i := by
    intro i j; rw [hd i j, hd j i]; dsimp [tripodMetric]
    by_cases h : c i = c j
    · simp [h]
    · have h' : c j ≠ c i := fun heq => h heq.symm
      simp [h, h']; grind
  rw [tripod_graphScore_decomp k W d c α hd]
  let x := crossWeight k W c 0 1
  let y := crossWeight k W c 0 2
  let z := crossWeight k W c 1 2
  change x * (α 0 + α 1) + y * (α 0 + α 2) + z * (α 1 + α 2) ≤ C
  have hx : 0 ≤ x := crossWeight_nonneg k W hW c 0 1
  have hy : 0 ≤ y := crossWeight_nonneg k W hW c 0 2
  have hz : 0 ≤ z := crossWeight_nonneg k W hW c 1 2
  have hd01 : 0 ≤ α 0 + α 1 := by have := hα 0; have := hα 1; grind
  have hd02 : 0 ≤ α 0 + α 2 := by have := hα 0; have := hα 2; grind
  have hd12 : 0 ≤ α 1 + α 2 := by have := hα 1; have := hα 2; grind
  obtain ⟨hC0, hxC, hyC, hzC, hS_xyz, hS_xzy, hS_yxz, hS_yzx, hS_zxy, hS_zyx⟩ := hOK
  have hxC' : x ≤ C := hxC
  have hyC' : y ≤ C := hyC
  have hzC' : z ≤ C := hzC
  have hne01 : (0 : Fin 3) ≠ 1 := by decide
  have hne02 : (0 : Fin 3) ≠ 2 := by decide
  have hne12 : (1 : Fin 3) ≠ 2 := by decide
  have hAll3 : ((∃ v0, c v0 = 0) ∧ (∃ v1, c v1 = 1) ∧ (∃ v2, c v2 = 2)) →
      ((0 < x ∧ 0 < y) ∨ (0 < x ∧ 0 < z) ∨ (0 < y ∧ 0 < z)) →
      x * (α 0 + α 1) + y * (α 0 + α 2) + z * (α 1 + α 2) ≤ C := by
    intro ⟨⟨v0, hv0⟩, ⟨v1, hv1⟩, ⟨v2, hv2⟩⟩ hTwoPos
    have hd_v01 : d v0 v1 = α 0 + α 1 := by rw [hd, tripodMetric]; simp [hv0, hv1, hne01]
    have hd_v02 : d v0 v2 = α 0 + α 2 := by rw [hd, tripodMetric]; simp [hv0, hv2, hne02]
    have hd_v12 : d v1 v2 = α 1 + α 2 := by rw [hd, tripodMetric]; simp [hv1, hv2, hne12]
    by_cases hxy : y ≤ x
    · by_cases hxz : z ≤ x
      · by_cases hyz : z ≤ y
        · obtain ⟨hI, hB⟩ := hS_xyz ⟨hyz, hxy⟩
          exact tripod_sorted_bound x y z (α 0 + α 1) (α 0 + α 2) (α 1 + α 2) C
            hz hyz hxy (by grind) hd01 hd02 hd12
            (fun m0 m1 m2 hm0 hm1 hm2 => by
              have hM := mass_test_three_any k d hDiag hSym hMass v0 v1 v2 m0 m1 m2 hm0 hm1 hm2
              rw [hd_v01, hd_v02, hd_v12] at hM; exact hM) hI hB
        · obtain ⟨hI, hB⟩ := hS_xzy ⟨by grind, hxz⟩
          have hRes := tripod_sorted_bound x z y (α 0 + α 1) (α 1 + α 2) (α 0 + α 2) C
            hy (by grind) hxz (by grind) hd01 hd12 hd02
            (fun m0 m1 m2 hm0 hm1 hm2 => by
              have hM := mass_test_three_any k d hDiag hSym hMass v1 v0 v2 m0 m1 m2 hm0 hm1 hm2
              rw [hSym v1 v0, hd_v01, hd_v12, hd_v02] at hM; exact hM) hI hB
          grind
      · obtain ⟨hI, hB⟩ := hS_zxy ⟨hxy, by grind⟩
        have hRes := tripod_sorted_bound z x y (α 1 + α 2) (α 0 + α 1) (α 0 + α 2) C
          hy hxy (by grind) (by grind) hd12 hd01 hd02
          (fun m0 m1 m2 hm0 hm1 hm2 => by
            have hM := mass_test_three_any k d hDiag hSym hMass v1 v2 v0 m0 m1 m2 hm0 hm1 hm2
            rw [hd_v12, hSym v1 v0, hd_v01, hSym v2 v0, hd_v02] at hM; exact hM) hI hB
        grind
    · by_cases hyz : z ≤ y
      · by_cases hxz : z ≤ x
        · obtain ⟨hI, hB⟩ := hS_yxz ⟨hxz, by grind⟩
          have hRes := tripod_sorted_bound y x z (α 0 + α 2) (α 0 + α 1) (α 1 + α 2) C
            hz hxz (by grind) (by grind) hd02 hd01 hd12
            (fun m0 m1 m2 hm0 hm1 hm2 => by
              have hM := mass_test_three_any k d hDiag hSym hMass v0 v2 v1 m0 m1 m2 hm0 hm1 hm2
              rw [hd_v02, hd_v01, hSym v2 v1, hd_v12] at hM; exact hM) hI hB
          grind
        · obtain ⟨hI, hB⟩ := hS_yzx ⟨by grind, hyz⟩
          have hRes := tripod_sorted_bound y z x (α 0 + α 2) (α 1 + α 2) (α 0 + α 1) C
            hx (by grind) hyz (by grind) hd02 hd12 hd01
            (fun m0 m1 m2 hm0 hm1 hm2 => by
              have hM := mass_test_three_any k d hDiag hSym hMass v2 v0 v1 m0 m1 m2 hm0 hm1 hm2
              rw [hSym v2 v0, hd_v02, hSym v2 v1, hd_v12, hd_v01] at hM; exact hM) hI hB
          grind
      · obtain ⟨hI, hB⟩ := hS_zyx ⟨by grind, by grind⟩
        have hRes := tripod_sorted_bound z y x (α 1 + α 2) (α 0 + α 2) (α 0 + α 1) C
          hx (by grind) (by grind) (by grind) hd12 hd02 hd01
          (fun m0 m1 m2 hm0 hm1 hm2 => by
            have hM := mass_test_three_any k d hDiag hSym hMass v2 v1 v0 m0 m1 m2 hm0 hm1 hm2
            rw [hSym v2 v1, hd_v12, hSym v2 v0, hd_v02, hSym v1 v0, hd_v01] at hM; exact hM) hI hB
        grind
  by_cases hxp : 0 < x
  · obtain ⟨h0, h1⟩ := occupied_of_crossWeight_pos k W c 0 1 hxp
    by_cases hyp : 0 < y
    · obtain ⟨_, h2⟩ := occupied_of_crossWeight_pos k W c 0 2 hyp
      exact hAll3 ⟨h0, h1, h2⟩ (Or.inl ⟨hxp, hyp⟩)
    · have hy0 : y = 0 := by grind
      by_cases hzp : 0 < z
      · obtain ⟨_, h2⟩ := occupied_of_crossWeight_pos k W c 1 2 hzp
        exact hAll3 ⟨h0, h1, h2⟩ (Or.inr (Or.inl ⟨hxp, hzp⟩))
      · have hz0 : z = 0 := by grind
        obtain ⟨v0, hv0⟩ := h0
        obtain ⟨v1, hv1⟩ := h1
        have h2pt : d v0 v1 ≤ 1 := mass_test_two_any k d hDiag hSym hMass v0 v1
        have hdv : d v0 v1 = α 0 + α 1 := by
          rw [hd v0 v1]; dsimp [tripodMetric]; rw [hv0, hv1]; simp [hne01]
        rw [hdv] at h2pt
        have hmul : 0 ≤ x * (1 - (α 0 + α 1)) := Rat.mul_nonneg hx (by grind)
        have hexp : x * (1 - (α 0 + α 1)) = x - x * (α 0 + α 1) := by grind
        rw [hy0, hz0]
        grind
  · have hx0 : x = 0 := by grind
    by_cases hyp : 0 < y
    · obtain ⟨h0, h2⟩ := occupied_of_crossWeight_pos k W c 0 2 hyp
      by_cases hzp : 0 < z
      · obtain ⟨h1, _⟩ := occupied_of_crossWeight_pos k W c 1 2 hzp
        exact hAll3 ⟨h0, h1, h2⟩ (Or.inr (Or.inr ⟨hyp, hzp⟩))
      · have hz0 : z = 0 := by grind
        obtain ⟨v0, hv0⟩ := h0
        obtain ⟨v2, hv2⟩ := h2
        have h2pt : d v0 v2 ≤ 1 := mass_test_two_any k d hDiag hSym hMass v0 v2
        have hdv : d v0 v2 = α 0 + α 2 := by
          rw [hd v0 v2]; dsimp [tripodMetric]; rw [hv0, hv2]; simp [hne02]
        rw [hdv] at h2pt
        have hmul : 0 ≤ y * (1 - (α 0 + α 2)) := Rat.mul_nonneg hy (by grind)
        have hexp : y * (1 - (α 0 + α 2)) = y - y * (α 0 + α 2) := by grind
        rw [hx0, hz0]
        grind
    · have hy0 : y = 0 := by grind
      by_cases hzp : 0 < z
      · obtain ⟨h1, h2⟩ := occupied_of_crossWeight_pos k W c 1 2 hzp
        obtain ⟨v1, hv1⟩ := h1
        obtain ⟨v2, hv2⟩ := h2
        have h2pt : d v1 v2 ≤ 1 := mass_test_two_any k d hDiag hSym hMass v1 v2
        have hdv : d v1 v2 = α 1 + α 2 := by
          rw [hd v1 v2]; dsimp [tripodMetric]; rw [hv1, hv2]; simp [hne12]
        rw [hdv] at h2pt
        have hmul : 0 ≤ z * (1 - (α 1 + α 2)) := Rat.mul_nonneg hz (by grind)
        have hexp : z * (1 - (α 1 + α 2)) = z - z * (α 1 + α 2) := by grind
        rw [hx0, hy0]
        grind
      · have hz0 : z = 0 := by grind
        grind

/-! ## Universal Integer-Matrix Bridge for `IsPseudometric`, `IsPtolemaic`, and `IsBergNikolaev` -/

theorem isPseudometric_of_int (k : Nat) (N : Fin k → Fin k → Int) (Q : Int)
    (d : Fin k → Fin k → Rat)
    (hQ : 0 < Q)
    (hd : ∀ i j, d i j = (N i j : Rat) / (Q : Rat))
    (hDiag : ∀ i, N i i = 0)
    (hNonneg : ∀ i j, 0 ≤ N i j)
    (hSym : ∀ i j, N i j = N j i)
    (hTri : ∀ i j m, N i m ≤ N i j + N j m) :
    IsPseudometric k d := by
  have hQr : (0 : Rat) < (Q : Rat) := by exact_mod_cast hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [hd i i, hDiag i]; grind
  · intro i j; rw [hd i j]
    have hN : (0 : Rat) ≤ (N i j : Rat) := by exact_mod_cast hNonneg i j
    apply le_of_mul_le_mul_pos_left hQr
    grind
  · intro i j; rw [hd i j, hd j i, hSym i j]
  · intro i j m; rw [hd i m, hd i j, hd j m]
    have hT : ((N i m : Int) : Rat) ≤ ((N i j + N j m : Int) : Rat) := by exact_mod_cast hTri i j m
    push_cast at hT
    apply le_of_mul_le_mul_pos_left hQr
    grind

theorem isPtolemaic_of_int (k : Nat) (N : Fin k → Fin k → Int) (Q : Int)
    (d : Fin k → Fin k → Rat)
    (hQ : 0 < Q)
    (hd : ∀ i j, d i j = (N i j : Rat) / (Q : Rat))
    (hPt : ∀ a b c e : Fin k, N a c * N b e ≤ N a b * N c e + N a e * N b c) :
    IsPtolemaic k d := by
  have hQr : (0 : Rat) < (Q : Rat) := by exact_mod_cast hQ
  have hQ2 : (0 : Rat) < (Q : Rat) * (Q : Rat) := Rat.mul_pos hQr hQr
  intro a b c e
  rw [hd a c, hd b e, hd a b, hd c e, hd a e, hd b c]
  have hP : ((N a c * N b e : Int) : Rat) ≤ ((N a b * N c e + N a e * N b c : Int) : Rat) := by
    exact_mod_cast hPt a b c e
  push_cast at hP
  apply le_of_mul_le_mul_pos_left hQ2
  grind

theorem isBergNikolaev_of_int (k : Nat) (N : Fin k → Fin k → Int) (Q : Int)
    (d : Fin k → Fin k → Rat)
    (hQ : 0 < Q)
    (hd : ∀ i j, d i j = (N i j : Rat) / (Q : Rat))
    (hBN : ∀ a b c e : Fin k,
      N a c * N a c + N b e * N b e ≤
        N a b * N a b + N b c * N b c + N c e * N c e + N e a * N e a) :
    IsBergNikolaev k d := by
  have hQr : (0 : Rat) < (Q : Rat) := by exact_mod_cast hQ
  have hQ2 : (0 : Rat) < (Q : Rat) * (Q : Rat) := Rat.mul_pos hQr hQr
  intro a b c e
  rw [hd a c, hd b e, hd a b, hd b c, hd c e, hd e a]
  have hB : ((N a c * N a c + N b e * N b e : Int) : Rat) ≤
            ((N a b * N a b + N b c * N b c + N c e * N c e + N e a * N e a : Int) : Rat) := by
    exact_mod_cast hBN a b c e
  push_cast at hB
  apply le_of_mul_le_mul_pos_left hQ2
  grind

end PtolemaicTripodThresholds
