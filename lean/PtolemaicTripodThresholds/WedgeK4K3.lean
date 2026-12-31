import PtolemaicTripodThresholds.Basic

/-!
# Connected 6-Vertex Threshold `n^* = 6` via `K_4 ∨ K_3` (`G#083`, 6 Vertices, 9 Edges)
(Zero-Import Lean 4 v4.37.1 over `Init`)
-/

namespace PtolemaicTripodThresholds

/-! ## 1. Pure-Integer `Bool` Bridge to `wintersTripleOK` -/

def intSortedOK (a b c p q : Int) : Bool :=
  if c ≤ b && b ≤ a then
    if 0 < c && a * b < (a + b) * c then
      let s := a * b + b * c + c * a
      decide (s * s * q ≤ 4 * a * b * c * p)
    else
      decide ((a + b) * q ≤ p)
  else
    true

def intTripleOK (x y z p q : Int) : Bool :=
  decide (0 ≤ p) && decide (0 < q) &&
  decide (x * q ≤ p) && decide (y * q ≤ p) && decide (z * q ≤ p) &&
  intSortedOK x y z p q && intSortedOK x z y p q &&
  intSortedOK y x z p q && intSortedOK y z x p q &&
  intSortedOK z x y p q && intSortedOK z y x p q

theorem wintersSortedOK_of_intSortedOK (a b c p q : Int) (hq : 0 < q)
    (hB : intSortedOK a b c p q = true) :
    wintersSortedOK (a : Rat) (b : Rat) (c : Rat) ((p : Rat) / (q : Rat)) := by
  intro ⟨hcb, hba⟩
  have hcb_i : c ≤ b := by exact_mod_cast hcb
  have hba_i : b ≤ a := by exact_mod_cast hba
  dsimp [intSortedOK] at hB
  have hcond1 : (decide (c ≤ b) && decide (b ≤ a)) = true := by
    simp [hcb_i, hba_i]
  rw [hcond1] at hB
  simp only [ite_true] at hB
  have hq_rat : (0 : Rat) < (q : Rat) := by exact_mod_cast hq
  constructor
  · intro ⟨hc_pos, hab_lt⟩
    have hc_i : 0 < c := by exact_mod_cast hc_pos
    have hab_i : a * b < (a + b) * c := by exact_mod_cast hab_lt
    have hcond2 : (decide (0 < c) && decide (a * b < (a + b) * c)) = true := by
      simp [hc_i, hab_i]
    rw [hcond2] at hB
    simp only [ite_true, decide_eq_true_eq] at hB
    have hRat : (((a * b + b * c + c * a) * (a * b + b * c + c * a) * q : Int) : Rat) ≤
                ((4 * a * b * c * p : Int) : Rat) := by exact_mod_cast hB
    push_cast at hRat
    apply le_of_mul_le_mul_pos_left hq_rat
    grind
  · intro hNotInt
    have hcond2 : (decide (0 < c) && decide (a * b < (a + b) * c)) = false := by
      cases hval : (decide (0 < c) && decide (a * b < (a + b) * c))
      · rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        exfalso
        apply hNotInt
        exact ⟨by exact_mod_cast hval.1, by exact_mod_cast hval.2⟩
    rw [hcond2] at hB
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at hB
    have hRat : (((a + b) * q : Int) : Rat) ≤ (p : Rat) := by exact_mod_cast hB
    push_cast at hRat
    apply le_of_mul_le_mul_pos_left hq_rat
    grind

theorem wintersTripleOK_of_intTripleOK (x y z p q : Int)
    (hB : intTripleOK x y z p q = true) :
    wintersTripleOK (x : Rat) (y : Rat) (z : Rat) ((p : Rat) / (q : Rat)) := by
  dsimp [intTripleOK] at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
  rcases hB with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hq0⟩, hxq⟩, hyq⟩, hzq⟩, s1⟩, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩
  have hq_rat : (0 : Rat) < (q : Rat) := by exact_mod_cast hq0
  have hp_rat : (0 : Rat) ≤ (p : Rat) := by exact_mod_cast hp0
  have hC0 : (0 : Rat) ≤ (p : Rat) / (q : Rat) := by
    apply le_of_mul_le_mul_pos_left hq_rat; grind
  have hxC : (x : Rat) ≤ (p : Rat) / (q : Rat) := by
    have hr : ((x * q : Int) : Rat) ≤ (p : Rat) := by exact_mod_cast hxq
    push_cast at hr; apply le_of_mul_le_mul_pos_left hq_rat; grind
  have hyC : (y : Rat) ≤ (p : Rat) / (q : Rat) := by
    have hr : ((y * q : Int) : Rat) ≤ (p : Rat) := by exact_mod_cast hyq
    push_cast at hr; apply le_of_mul_le_mul_pos_left hq_rat; grind
  have hzC : (z : Rat) ≤ (p : Rat) / (q : Rat) := by
    have hr : ((z * q : Int) : Rat) ≤ (p : Rat) := by exact_mod_cast hzq
    push_cast at hr; apply le_of_mul_le_mul_pos_left hq_rat; grind
  exact ⟨hC0, hxC, hyC, hzC,
    wintersSortedOK_of_intSortedOK x y z p q hq0 s1,
    wintersSortedOK_of_intSortedOK x z y p q hq0 s2,
    wintersSortedOK_of_intSortedOK y x z p q hq0 s3,
    wintersSortedOK_of_intSortedOK y z x p q hq0 s4,
    wintersSortedOK_of_intSortedOK z x y p q hq0 s5,
    wintersSortedOK_of_intSortedOK z y x p q hq0 s6⟩

/-! ## 2. Graph Definition of `K_4 ∨ K_3` (`G#083`) and Global `L_3 = 49 / 8` -/

def wedgeK4K3 (i j : Fin 6) : Rat :=
  if i = j then 0
  else if (i.val < 4 ∧ j.val < 4) ∨ ((i.val = 0 ∨ i.val ≥ 4) ∧ (j.val = 0 ∨ j.val ≥ 4)) then 1
  else 0

theorem wedgeK4K3_nonneg (i j : Fin 6) : 0 ≤ wedgeK4K3 i j := by
  dsimp [wedgeK4K3]
  by_cases h1 : i = j
  · simp [h1]
  · simp [h1]; split <;> grind

def edgeCutInt (ci cj r s : Fin 3) : Int :=
  if (ci = r ∧ cj = s) ∨ (ci = s ∧ cj = r) then 1 else 0

def wedgeCrossInt (c0 c1 c2 c3 c4 c5 r s : Fin 3) : Int :=
  edgeCutInt c0 c1 r s + edgeCutInt c0 c2 r s + edgeCutInt c0 c3 r s +
  edgeCutInt c1 c2 r s + edgeCutInt c1 c3 r s + edgeCutInt c2 c3 r s +
  edgeCutInt c0 c4 r s + edgeCutInt c0 c5 r s + edgeCutInt c4 c5 r s

theorem edgeCut_pair_eq (ci cj r s : Fin 3) (_hrs : r ≠ s) :
    ((if (ci = r ∧ cj = s) ∨ (ci = s ∧ cj = r) then (1 : Rat) else 0) +
     (if (cj = r ∧ ci = s) ∨ (cj = s ∧ ci = r) then (1 : Rat) else 0)) / 2 =
    ((edgeCutInt ci cj r s : Int) : Rat) := by
  rcases ci with ⟨civ, hciv⟩; rcases cj with ⟨cjv, hcjv⟩
  rcases r with ⟨rv, hrv⟩; rcases s with ⟨sv, hsv⟩
  have hci : civ = 0 ∨ civ = 1 ∨ civ = 2 := by omega
  have hcj : cjv = 0 ∨ cjv = 1 ∨ cjv = 2 := by omega
  have hr : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
  have hs : sv = 0 ∨ sv = 1 ∨ sv = 2 := by omega
  (rcases hci with rfl | rfl | rfl) <;> (rcases hcj with rfl | rfl | rfl) <;>
    (rcases hr with rfl | rfl | rfl) <;> (rcases hs with rfl | rfl | rfl) <;>
    (try contradiction) <;>
    dsimp [edgeCutInt] <;> (try simp (config := { decide := true })) <;> (try push_cast) <;> try grind

theorem wedge_crossWeight_eq_int (c : Fin 6 → Fin 3) (r s : Fin 3) (hrs : r ≠ s) :
    crossWeight 6 wedgeK4K3 c r s =
      ((wedgeCrossInt (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩)
                      (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) r s : Int) : Rat) := by
  dsimp [crossWeight]
  rw [sumFin6_eq]
  simp only [sumFin6_eq, wedgeK4K3]
  have h01 := edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) r s hrs
  have h02 := edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨2, by omega⟩) r s hrs
  have h03 := edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h12 := edgeCut_pair_eq (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) r s hrs
  have h13 := edgeCut_pair_eq (c ⟨1, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h23 := edgeCut_pair_eq (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h04 := edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨4, by omega⟩) r s hrs
  have h05 := edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨5, by omega⟩) r s hrs
  have h45 := edgeCut_pair_eq (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) r s hrs
  have hSelf : ∀ x : Fin 3, (if (x = r ∧ x = s) ∨ (x = s ∧ x = r) then (0 : Rat) else 0) = 0 := by
    intro x; split <;> rfl
  dsimp [wedgeCrossInt]
  push_cast
  -- Simplify all concrete index comparisons `< 4`, `= 0`, `≥ 4`, `(⟨a, _⟩ : Fin 6) = ⟨b, _⟩`
  have f00 : (⟨0, by omega⟩ : Fin 6) = ⟨0, by omega⟩ := rfl
  simp (config := { decide := true })
  grind

theorem wedge_all_729_colorings_int :
    ∀ c0 c1 c2 c3 c4 c5 : Fin 3,
      intTripleOK (wedgeCrossInt c0 c1 c2 c3 c4 c5 0 1)
                  (wedgeCrossInt c0 c1 c2 c3 c4 c5 0 2)
                  (wedgeCrossInt c0 c1 c2 c3 c4 c5 1 2) 49 8 = true := by
  decide

theorem wedgeK4K3_L3_upper_bound (d : Fin 6 → Fin 6 → Rat)
    (hTrip : IsNormalizedTripod 6 d) :
    graphScore 6 wedgeK4K3 d ≤ 49 / 8 := by
  obtain ⟨c, α, hα, hd, hMass⟩ := hTrip
  apply tripod_coloring_bound 6 wedgeK4K3 d wedgeK4K3_nonneg c α hα hd hMass (49 / 8)
  rw [wedge_crossWeight_eq_int c 0 1 (by decide),
      wedge_crossWeight_eq_int c 0 2 (by decide),
      wedge_crossWeight_eq_int c 1 2 (by decide)]
  have hInt := wedge_all_729_colorings_int
    (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩)
    (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩)
  exact wintersTripleOK_of_intTripleOK _ _ _ 49 8 hInt

/-! ## 3. Canonical Optimal `(3, 3, 2)` Tripod Attainment of `49 / 8` -/

def wedgeOptColoring (i : Fin 6) : Fin 3 :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 2

def wedgeOptArms (r : Fin 3) : Rat :=
  match r.val with
  | 0 => 21 / 32
  | 1 => 7 / 32
  | _ => 7 / 32

def wedgeOptimalTripod (i j : Fin 6) : Rat :=
  tripodMetric 6 wedgeOptColoring wedgeOptArms i j

def wedgeOptimalTripodInt (i j : Fin 6) : Int :=
  let ci := wedgeOptColoring i
  let cj := wedgeOptColoring j
  if ci = cj then 0
  else if ci = 0 ∨ cj = 0 then 28
  else 14

theorem wedgeOptimalTripod_eq_int (i j : Fin 6) :
    wedgeOptimalTripod i j = (wedgeOptimalTripodInt i j : Rat) / (32 : Rat) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 := by omega
  (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (rcases hj with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    dsimp [wedgeOptimalTripod, tripodMetric, wedgeOptColoring, wedgeOptArms, wedgeOptimalTripodInt] <;>
    (try simp (config := { decide := true })) <;> (try push_cast) <;> try grind

theorem wedgeOptimalTripod_sos (u : Fin 6 → Rat) :
    let L0 := u ⟨0, by omega⟩ + u ⟨1, by omega⟩
    let L1 := u ⟨2, by omega⟩ + u ⟨4, by omega⟩
    let L2 := u ⟨3, by omega⟩ + u ⟨5, by omega⟩
    let S := sumFin 6 u
    S * S - 2 * sumFin 6 (fun i => sumFin 6 (fun j => u i * u j * wedgeOptimalTripod i j)) =
      4 * ((21 / 32 : Rat) * ((L0 - (3 / 7 : Rat) * S) * (L0 - (3 / 7 : Rat) * S)) +
           (7 / 32 : Rat) * ((L1 - (2 / 7 : Rat) * S) * (L1 - (2 / 7 : Rat) * S)) +
           (7 / 32 : Rat) * ((L2 - (2 / 7 : Rat) * S) * (L2 - (2 / 7 : Rat) * S))) := by
  simp only [sumFin6_eq, wedgeOptimalTripod, tripodMetric, wedgeOptColoring, wedgeOptArms]
  simp (config := { decide := true })
  grind

theorem wedgeK4K3_tripod_attains_49_div_8 :
    IsNormalizedTripod 6 wedgeOptimalTripod ∧
    IsAdmissible 6 wedgeOptimalTripod ∧
    graphScore 6 wedgeK4K3 wedgeOptimalTripod = 49 / 8 := by
  have hMass : IsMassAdmissible 6 wedgeOptimalTripod := by
    intro u _hu
    have hId := wedgeOptimalTripod_sos u
    dsimp only at hId
    have hs0 := rat_sq_nonneg ((u ⟨0, by omega⟩ + u ⟨1, by omega⟩) - (3 / 7 : Rat) * sumFin 6 u)
    have hs1 := rat_sq_nonneg ((u ⟨2, by omega⟩ + u ⟨4, by omega⟩) - (2 / 7 : Rat) * sumFin 6 u)
    have hs2 := rat_sq_nonneg ((u ⟨3, by omega⟩ + u ⟨5, by omega⟩) - (2 / 7 : Rat) * sumFin 6 u)
    have hm0 := Rat.mul_nonneg (a := (21 / 32 : Rat)) (by grind) hs0
    have hm1 := Rat.mul_nonneg (a := (7 / 32 : Rat)) (by grind) hs1
    have hm2 := Rat.mul_nonneg (a := (7 / 32 : Rat)) (by grind) hs2
    grind
  have hTrip : IsNormalizedTripod 6 wedgeOptimalTripod := by
    refine ⟨wedgeOptColoring, wedgeOptArms, ?_, fun _ _ => rfl, hMass⟩
    intro r; rcases r with ⟨rv, hrv⟩
    have : rv = 0 ∨ rv = 1 ∨ rv = 2 := by omega
    rcases this with rfl | rfl | rfl <;> dsimp [wedgeOptArms] <;> grind
  have hPseudo : IsPseudometric 6 wedgeOptimalTripod :=
    isPseudometric_of_int 6 wedgeOptimalTripodInt 32 wedgeOptimalTripod (by decide)
      wedgeOptimalTripod_eq_int (by decide) (by decide) (by decide) (by decide)
  have hPtol : IsPtolemaic 6 wedgeOptimalTripod :=
    isPtolemaic_of_int 6 wedgeOptimalTripodInt 32 wedgeOptimalTripod (by decide)
      wedgeOptimalTripod_eq_int (by decide)
  have hScore : graphScore 6 wedgeK4K3 wedgeOptimalTripod = 49 / 8 := by
    dsimp [graphScore]
    simp only [sumFin6_eq, wedgeK4K3, wedgeOptimalTripod, tripodMetric, wedgeOptColoring, wedgeOptArms]
    simp (config := { decide := true })
    grind
  exact ⟨hTrip, ⟨hPseudo, hPtol, hMass⟩, hScore⟩

/-! ## 4. Closed-Form 6-Vertex Ptolemaic Witness `D^*` Achieving `9801 / 1600 > 49 / 8` -/

def wedgeWitnessD (i j : Fin 6) : Rat :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val ≥ 1 ∧ j.val ≤ 3) ∨ (j.val = 0 ∧ i.val ≥ 1 ∧ i.val ≤ 3) then 33 / 50
  else if (i.val ≥ 1 ∧ i.val ≤ 3 ∧ j.val ≥ 1 ∧ j.val ≤ 3) then 33 / 50
  else if (i.val = 0 ∧ j.val ≥ 4) ∨ (j.val = 0 ∧ i.val ≥ 4) then 33 / 40
  else if (i.val ≥ 4 ∧ j.val ≥ 4) then 33 / 64
  else 33 / 80

/-- Integer numerator matrix `1600 * D^*(i, j)`:
`(1056, 1056, 1320, 825, 660) = 33 * (32, 32, 40, 25, 20)`. -/
def wedgeWitnessInt (i j : Fin 6) : Int :=
  if i = j then 0
  else if (i.val = 0 ∧ j.val ≥ 1 ∧ j.val ≤ 3) ∨ (j.val = 0 ∧ i.val ≥ 1 ∧ i.val ≤ 3) then 1056
  else if i.val ≥ 1 ∧ i.val ≤ 3 ∧ j.val ≥ 1 ∧ j.val ≤ 3 then 1056
  else if (i.val = 0 ∧ j.val ≥ 4) ∨ (j.val = 0 ∧ i.val ≥ 4) then 1320
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 825
  else 660

theorem wedgeWitnessD_eq_int (i j : Fin 6) :
    wedgeWitnessD i j = (wedgeWitnessInt i j : Rat) / (1600 : Rat) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 := by omega
  (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (rcases hj with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    dsimp [wedgeWitnessD, wedgeWitnessInt] <;>
    (try simp (config := { decide := true })) <;> (try push_cast) <;> try grind

theorem wedgeWitnessD_five_square_sos (u : Fin 6 → Rat) :
    let u0 := u ⟨0, by omega⟩
    let u1 := u ⟨1, by omega⟩
    let u2 := u ⟨2, by omega⟩
    let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩
    let u5 := u ⟨5, by omega⟩
    let U1 := u1 + u2 + u3
    let U2 := u4 + u5
    let S := sumFin 6 u
    S * S - 2 * sumFin 6 (fun i => sumFin 6 (fun j => u i * u j * wedgeWitnessD i j)) =
      (u0 - (8 / 25 : Rat) * U1 - (13 / 20 : Rat) * U2) *
        (u0 - (8 / 25 : Rat) * U1 - (13 / 20 : Rat) * U2) +
      (11 / 625 : Rat) * ((U1 - (15 / 8 : Rat) * U2) * (U1 - (15 / 8 : Rat) * U2)) +
      (33 / 25 : Rat) * ((u1 - U1 / 3) * (u1 - U1 / 3) +
                         (u2 - U1 / 3) * (u2 - U1 / 3) +
                         (u3 - U1 / 3) * (u3 - U1 / 3)) +
      (33 / 64 : Rat) * ((u4 - u5) * (u4 - u5)) := by
  simp only [sumFin6_eq, wedgeWitnessD]
  simp (config := { decide := true })
  grind

theorem wedgeK4K3_strict_ptolemaic_separation :
    IsAdmissible 6 wedgeWitnessD ∧
    graphScore 6 wedgeK4K3 wedgeWitnessD = 9801 / 1600 ∧
    (49 / 8 : Rat) < graphScore 6 wedgeK4K3 wedgeWitnessD ∧
    (∀ d : Fin 6 → Fin 6 → Rat, IsNormalizedTripod 6 d →
      graphScore 6 wedgeK4K3 d < graphScore 6 wedgeK4K3 wedgeWitnessD) := by
  have hMass : IsMassAdmissible 6 wedgeWitnessD := by
    intro u _hu
    have hId := wedgeWitnessD_five_square_sos u
    dsimp only at hId
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩
    let u3 := u ⟨3, by omega⟩; let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩
    let U1 := u1 + u2 + u3; let U2 := u4 + u5
    have sA := rat_sq_nonneg (u0 - (8 / 25 : Rat) * U1 - (13 / 20 : Rat) * U2)
    have sB := Rat.mul_nonneg (a := (11 / 625 : Rat)) (by grind) (rat_sq_nonneg (U1 - (15 / 8 : Rat) * U2))
    have sC1 := rat_sq_nonneg (u1 - U1 / 3)
    have sC2 := rat_sq_nonneg (u2 - U1 / 3)
    have sC3 := rat_sq_nonneg (u3 - U1 / 3)
    have sC := Rat.mul_nonneg (a := (33 / 25 : Rat)) (by grind) (by grind : 0 ≤ (u1 - U1 / 3) * (u1 - U1 / 3) + (u2 - U1 / 3) * (u2 - U1 / 3) + (u3 - U1 / 3) * (u3 - U1 / 3))
    have sD := Rat.mul_nonneg (a := (33 / 64 : Rat)) (by grind) (rat_sq_nonneg (u4 - u5))
    grind
  have hPseudo : IsPseudometric 6 wedgeWitnessD :=
    isPseudometric_of_int 6 wedgeWitnessInt 1600 wedgeWitnessD (by decide)
      wedgeWitnessD_eq_int (by decide) (by decide) (by decide) (by decide)
  have hPtol : IsPtolemaic 6 wedgeWitnessD :=
    isPtolemaic_of_int 6 wedgeWitnessInt 1600 wedgeWitnessD (by decide)
      wedgeWitnessD_eq_int (by decide)
  have hScore : graphScore 6 wedgeK4K3 wedgeWitnessD = 9801 / 1600 := by
    dsimp [graphScore]
    simp only [sumFin6_eq, wedgeK4K3, wedgeWitnessD]
    simp (config := { decide := true })
    grind
  have hGt : (49 / 8 : Rat) < graphScore 6 wedgeK4K3 wedgeWitnessD := by
    rw [hScore]; grind
  refine ⟨⟨hPseudo, hPtol, hMass⟩, hScore, hGt, ?_⟩
  intro d hTrip
  have hLe := wedgeK4K3_L3_upper_bound d hTrip
  grind

theorem wedgeWitnessD_violates_berg_nikolaev :
    ¬ IsBergNikolaev 6 wedgeWitnessD := by
  intro hBN
  have h := hBN ⟨1, by omega⟩ ⟨4, by omega⟩ ⟨2, by omega⟩ ⟨5, by omega⟩
  dsimp [wedgeWitnessD] at h
  simp (config := { decide := true }) at h
  grind

def wedgeWitnessPStar (i : Fin 6) : Rat :=
  match i.val with
  | 0 => 10 / 33
  | 1 => 5 / 33
  | 2 => 5 / 33
  | 3 => 5 / 33
  | _ => 4 / 33

def ratAbs (x : Rat) : Rat :=
  if 0 ≤ x then x else -x

theorem wedgeWitnessD_constant_potential_and_l1_radius :
    (∀ i : Fin 6, 0 ≤ wedgeWitnessPStar i) ∧
    sumFin 6 wedgeWitnessPStar = 1 ∧
    (∀ i : Fin 6, sumFin 6 (fun j => wedgeWitnessD i j * wedgeWitnessPStar j) = 1 / 2) ∧
    2 * sumFin 6 (fun i => sumFin 6 (fun j => wedgeWitnessPStar i * wedgeWitnessPStar j * wedgeWitnessD i j)) = 1 ∧
    sumFin 6 (fun i => ratAbs (wedgeWitnessPStar i - 1 / 6)) = 3 / 11 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [wedgeWitnessPStar] <;> grind
  · simp only [sumFin6_eq, wedgeWitnessPStar]
    grind
  · intro i
    rcases i with ⟨iv, hiv⟩
    have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 := by omega
    (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [sumFin6_eq, wedgeWitnessD, wedgeWitnessPStar] <;>
      simp (config := { decide := true }) <;>
      grind
  · simp only [sumFin6_eq, wedgeWitnessD, wedgeWitnessPStar]
    simp (config := { decide := true })
    grind
  · simp only [sumFin6_eq, wedgeWitnessPStar, ratAbs]
    have h0 : (0 : Rat) ≤ (10 / 33 : Rat) - 1 / 6 := by grind
    have h1 : ¬ ((0 : Rat) ≤ (5 / 33 : Rat) - 1 / 6) := by grind
    have h4 : ¬ ((0 : Rat) ≤ (4 / 33 : Rat) - 1 / 6) := by grind
    simp only [h0, h1, h4, ite_true, ite_false]
    grind

end PtolemaicTripodThresholds
