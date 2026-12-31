import PtolemaicTripodThresholds.WedgeK4K3

/-!
# Disconnected 7-Vertex Threshold `n_disc^* = 7` and Three-Way Separation on `K_4 ⊔ K_3`
(Zero-Import Lean 4 v4.37.1 over `Init`)
-/

namespace PtolemaicTripodThresholds

/-! ## 1. Graph Definitions (`K_4 ⊔ K_3` and `K_4(3) ⊔ K_3(4)`) and Global `L_3` Bounds -/

def disjointK4K3 (i j : Fin 7) : Rat :=
  if i = j then 0
  else if (i.val < 4 ∧ j.val < 4) ∨ (i.val ≥ 4 ∧ j.val ≥ 4) then 1
  else 0

def weightedK4K3_3_4 (i j : Fin 7) : Rat :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 3
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 4
  else 0

theorem disjointK4K3_nonneg (i j : Fin 7) : 0 ≤ disjointK4K3 i j := by
  dsimp [disjointK4K3]
  by_cases h : i = j
  · simp [h]
  · simp [h]; split <;> grind

theorem weightedK4K3_3_4_nonneg (i j : Fin 7) : 0 ≤ weightedK4K3_3_4 i j := by
  dsimp [weightedK4K3_3_4]
  by_cases h : i = j
  · simp [h]
  · simp [h]; split
    · grind
    · split <;> grind

def disjointCrossInt (c0 c1 c2 c3 c4 c5 c6 r s : Fin 3) : Int :=
  edgeCutInt c0 c1 r s + edgeCutInt c0 c2 r s + edgeCutInt c0 c3 r s +
  edgeCutInt c1 c2 r s + edgeCutInt c1 c3 r s + edgeCutInt c2 c3 r s +
  edgeCutInt c4 c5 r s + edgeCutInt c4 c6 r s + edgeCutInt c5 c6 r s

def weightedCrossInt_3_4 (c0 c1 c2 c3 c4 c5 c6 r s : Fin 3) : Int :=
  3 * (edgeCutInt c0 c1 r s + edgeCutInt c0 c2 r s + edgeCutInt c0 c3 r s +
       edgeCutInt c1 c2 r s + edgeCutInt c1 c3 r s + edgeCutInt c2 c3 r s) +
  4 * (edgeCutInt c4 c5 r s + edgeCutInt c4 c6 r s + edgeCutInt c5 c6 r s)

theorem if_mul_one_rat (P : Prop) [Decidable P] (w : Rat) :
    (if P then w else (0 : Rat)) = w * (if P then (1 : Rat) else 0) := by
  by_cases h : P <;> simp [h]

theorem weighted_edgeCut_pair_eq (ci cj r s : Fin 3) (hrs : r ≠ s) :
    (if (ci = r ∧ cj = s) ∨ (ci = s ∧ cj = r) then (1 : Rat) else 0) +
    (if (cj = r ∧ ci = s) ∨ (cj = s ∧ ci = r) then (1 : Rat) else 0) =
    2 * ((edgeCutInt ci cj r s : Int) : Rat) := by
  have h1 := edgeCut_pair_eq ci cj r s hrs
  grind

theorem crossWeight_eq_mul_one (k : Nat) (W : Fin k → Fin k → Rat) (c : Fin k → Fin 3) (r s : Fin 3) :
    crossWeight k W c r s =
      (sumFin k (fun i => sumFin k (fun j =>
        W i j * (if (c i = r ∧ c j = s) ∨ (c i = s ∧ c j = r) then (1 : Rat) else 0)))) / 2 := by
  dsimp [crossWeight]
  congr 1
  congr 1; funext i; congr 1; funext j
  exact if_mul_one_rat _ (W i j)

theorem disjoint_crossWeight_eq_int (c : Fin 7 → Fin 3) (r s : Fin 3) (hrs : r ≠ s) :
    crossWeight 7 disjointK4K3 c r s =
      ((disjointCrossInt (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩)
                         (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩)
                         (c ⟨6, by omega⟩) r s : Int) : Rat) := by
  rw [crossWeight_eq_mul_one]
  simp only [sumFin7_eq, disjointK4K3]
  have h01 := weighted_edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) r s hrs
  have h02 := weighted_edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨2, by omega⟩) r s hrs
  have h03 := weighted_edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h12 := weighted_edgeCut_pair_eq (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) r s hrs
  have h13 := weighted_edgeCut_pair_eq (c ⟨1, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h23 := weighted_edgeCut_pair_eq (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h45 := weighted_edgeCut_pair_eq (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) r s hrs
  have h46 := weighted_edgeCut_pair_eq (c ⟨4, by omega⟩) (c ⟨6, by omega⟩) r s hrs
  have h56 := weighted_edgeCut_pair_eq (c ⟨5, by omega⟩) (c ⟨6, by omega⟩) r s hrs
  dsimp [disjointCrossInt]
  push_cast at h01 h02 h03 h12 h13 h23 h45 h46 h56 ⊢
  simp (config := { decide := true }) at h01 h02 h03 h12 h13 h23 h45 h46 h56 ⊢
  grind

theorem weighted_crossWeight_eq_int (c : Fin 7 → Fin 3) (r s : Fin 3) (hrs : r ≠ s) :
    crossWeight 7 weightedK4K3_3_4 c r s =
      ((weightedCrossInt_3_4 (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩)
                             (c ⟨3, by omega⟩) (c ⟨4, by omega⟩) (c ⟨5, by omega⟩)
                             (c ⟨6, by omega⟩) r s : Int) : Rat) := by
  rw [crossWeight_eq_mul_one]
  simp only [sumFin7_eq, weightedK4K3_3_4]
  have h01 := weighted_edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) r s hrs
  have h02 := weighted_edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨2, by omega⟩) r s hrs
  have h03 := weighted_edgeCut_pair_eq (c ⟨0, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h12 := weighted_edgeCut_pair_eq (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) r s hrs
  have h13 := weighted_edgeCut_pair_eq (c ⟨1, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h23 := weighted_edgeCut_pair_eq (c ⟨2, by omega⟩) (c ⟨3, by omega⟩) r s hrs
  have h45 := weighted_edgeCut_pair_eq (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) r s hrs
  have h46 := weighted_edgeCut_pair_eq (c ⟨4, by omega⟩) (c ⟨6, by omega⟩) r s hrs
  have h56 := weighted_edgeCut_pair_eq (c ⟨5, by omega⟩) (c ⟨6, by omega⟩) r s hrs
  dsimp [weightedCrossInt_3_4]
  push_cast at h01 h02 h03 h12 h13 h23 h45 h46 h56 ⊢
  simp (config := { decide := true }) at h01 h02 h03 h12 h13 h23 h45 h46 h56 ⊢
  grind

theorem disjoint_all_2187_colorings_int :
    ∀ c0 c1 c2 c3 c4 c5 c6 : Fin 3,
      intTripleOK (disjointCrossInt c0 c1 c2 c3 c4 c5 c6 0 1)
                  (disjointCrossInt c0 c1 c2 c3 c4 c5 c6 0 2)
                  (disjointCrossInt c0 c1 c2 c3 c4 c5 c6 1 2) 49 8 = true := by
  decide

theorem weighted_all_2187_colorings_int :
    ∀ c0 c1 c2 c3 c4 c5 c6 : Fin 3,
      intTripleOK (weightedCrossInt_3_4 c0 c1 c2 c3 c4 c5 c6 0 1)
                  (weightedCrossInt_3_4 c0 c1 c2 c3 c4 c5 c6 0 2)
                  (weightedCrossInt_3_4 c0 c1 c2 c3 c4 c5 c6 1 2) 144 7 = true := by
  decide

theorem disjointK4K3_L3_upper_bound (d : Fin 7 → Fin 7 → Rat)
    (hTrip : IsNormalizedTripod 7 d) :
    graphScore 7 disjointK4K3 d ≤ 49 / 8 := by
  obtain ⟨c, α, hα, hd, hMass⟩ := hTrip
  apply tripod_coloring_bound 7 disjointK4K3 d disjointK4K3_nonneg c α hα hd hMass (49 / 8)
  rw [disjoint_crossWeight_eq_int c 0 1 (by decide),
      disjoint_crossWeight_eq_int c 0 2 (by decide),
      disjoint_crossWeight_eq_int c 1 2 (by decide)]
  have hInt := disjoint_all_2187_colorings_int
    (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩)
    (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) (c ⟨6, by omega⟩)
  exact wintersTripleOK_of_intTripleOK _ _ _ 49 8 hInt

theorem weightedK4K3_3_4_L3_upper_bound (d : Fin 7 → Fin 7 → Rat)
    (hTrip : IsNormalizedTripod 7 d) :
    graphScore 7 weightedK4K3_3_4 d ≤ 144 / 7 := by
  obtain ⟨c, α, hα, hd, hMass⟩ := hTrip
  apply tripod_coloring_bound 7 weightedK4K3_3_4 d weightedK4K3_3_4_nonneg c α hα hd hMass (144 / 7)
  rw [weighted_crossWeight_eq_int c 0 1 (by decide),
      weighted_crossWeight_eq_int c 0 2 (by decide),
      weighted_crossWeight_eq_int c 1 2 (by decide)]
  have hInt := weighted_all_2187_colorings_int
    (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) (c ⟨2, by omega⟩) (c ⟨3, by omega⟩)
    (c ⟨4, by omega⟩) (c ⟨5, by omega⟩) (c ⟨6, by omega⟩)
  exact wintersTripleOK_of_intTripleOK _ _ _ 144 7 hInt

/-! ## 2. Exact Ptolemaic Constant `B_PZ(K_4 ⊔ K_3) = 25 / 4` (and `21` on `K_4(3) ⊔ K_3(4)`) -/

def disjointWitnessD7 (i j : Fin 7) : Rat :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 2 / 3
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 3 / 4
  else 1 / 2

def disjointWitnessD7Int (i j : Fin 7) : Int :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 8
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 9
  else 6

theorem disjointWitnessD7_eq_int (i j : Fin 7) :
    disjointWitnessD7 i j = (disjointWitnessD7Int i j : Rat) / (12 : Rat) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 := by omega
  (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    dsimp [disjointWitnessD7, disjointWitnessD7Int] <;>
    (try simp (config := { decide := true })) <;> (try push_cast) <;> try grind

theorem disjointWitnessD7_block_sos (u : Fin 7 → Rat) :
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩; let u6 := u ⟨6, by omega⟩
    let A := u0 + u1 + u2 + u3
    let B := u4 + u5 + u6
    let S := sumFin 7 u
    S * S - 2 * sumFin 7 (fun i => sumFin 7 (fun j => u i * u j * disjointWitnessD7 i j)) =
      (4 / 3 : Rat) * ((u0 - A / 4) * (u0 - A / 4) + (u1 - A / 4) * (u1 - A / 4) +
                       (u2 - A / 4) * (u2 - A / 4) + (u3 - A / 4) * (u3 - A / 4)) +
      (3 / 2 : Rat) * ((u4 - B / 3) * (u4 - B / 3) + (u5 - B / 3) * (u5 - B / 3) +
                       (u6 - B / 3) * (u6 - B / 3)) := by
  simp only [sumFin7_eq, disjointWitnessD7]
  simp (config := { decide := true })
  grind

theorem disjointK4K3_component_bounds (d : Fin 7 → Fin 7 → Rat)
    (hDiag : ∀ i, d i i = 0) (hMass : IsMassAdmissible 7 d) :
    d ⟨0, by omega⟩ ⟨1, by omega⟩ + d ⟨1, by omega⟩ ⟨0, by omega⟩ +
    d ⟨0, by omega⟩ ⟨2, by omega⟩ + d ⟨2, by omega⟩ ⟨0, by omega⟩ +
    d ⟨0, by omega⟩ ⟨3, by omega⟩ + d ⟨3, by omega⟩ ⟨0, by omega⟩ +
    d ⟨1, by omega⟩ ⟨2, by omega⟩ + d ⟨2, by omega⟩ ⟨1, by omega⟩ +
    d ⟨1, by omega⟩ ⟨3, by omega⟩ + d ⟨3, by omega⟩ ⟨1, by omega⟩ +
    d ⟨2, by omega⟩ ⟨3, by omega⟩ + d ⟨3, by omega⟩ ⟨2, by omega⟩ ≤ 8 ∧
    d ⟨4, by omega⟩ ⟨5, by omega⟩ + d ⟨5, by omega⟩ ⟨4, by omega⟩ +
    d ⟨4, by omega⟩ ⟨6, by omega⟩ + d ⟨6, by omega⟩ ⟨4, by omega⟩ +
    d ⟨5, by omega⟩ ⟨6, by omega⟩ + d ⟨6, by omega⟩ ⟨5, by omega⟩ ≤ 9 / 2 := by
  let u4 : Fin 7 → Rat := fun i => if i.val < 4 then 1 else 0
  let u3 : Fin 7 → Rat := fun i => if i.val ≥ 4 then 1 else 0
  have h4 := hMass u4 (fun i => by dsimp [u4]; split <;> grind)
  have h3 := hMass u3 (fun i => by dsimp [u3]; split <;> grind)
  simp only [sumFin7_eq, u4, u3] at h4 h3
  simp (config := { decide := true }) [hDiag] at h4 h3 ⊢
  constructor <;> grind

theorem disjointK4K3_ptolemaic_eq_25_div_4 :
    IsAdmissible 7 disjointWitnessD7 ∧
    graphScore 7 disjointK4K3 disjointWitnessD7 = 25 / 4 ∧
    graphScore 7 weightedK4K3_3_4 disjointWitnessD7 = 21 ∧
    (∀ d : Fin 7 → Fin 7 → Rat, (∀ i, d i i = 0) → IsMassAdmissible 7 d →
      graphScore 7 disjointK4K3 d ≤ 25 / 4 ∧
      graphScore 7 weightedK4K3_3_4 d ≤ 21) ∧
    (∀ d : Fin 7 → Fin 7 → Rat, IsNormalizedTripod 7 d →
      graphScore 7 disjointK4K3 d < graphScore 7 disjointK4K3 disjointWitnessD7 ∧
      graphScore 7 weightedK4K3_3_4 d < graphScore 7 weightedK4K3_3_4 disjointWitnessD7) := by
  have hMass : IsMassAdmissible 7 disjointWitnessD7 := by
    intro u _hu
    have hId := disjointWitnessD7_block_sos u
    dsimp only at hId
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩; let u6 := u ⟨6, by omega⟩
    let A := u0 + u1 + u2 + u3; let B := u4 + u5 + u6
    have s0 := rat_sq_nonneg (u0 - A / 4); have s1 := rat_sq_nonneg (u1 - A / 4)
    have s2 := rat_sq_nonneg (u2 - A / 4); have s3 := rat_sq_nonneg (u3 - A / 4)
    have s4 := rat_sq_nonneg (u4 - B / 3); have s5 := rat_sq_nonneg (u5 - B / 3); have s6 := rat_sq_nonneg (u6 - B / 3)
    have m4 := Rat.mul_nonneg (a := (4 / 3 : Rat)) (by grind) (by grind : 0 ≤ (u0 - A / 4) * (u0 - A / 4) + (u1 - A / 4) * (u1 - A / 4) + (u2 - A / 4) * (u2 - A / 4) + (u3 - A / 4) * (u3 - A / 4))
    have m3 := Rat.mul_nonneg (a := (3 / 2 : Rat)) (by grind) (by grind : 0 ≤ (u4 - B / 3) * (u4 - B / 3) + (u5 - B / 3) * (u5 - B / 3) + (u6 - B / 3) * (u6 - B / 3))
    grind
  have hPseudo : IsPseudometric 7 disjointWitnessD7 :=
    isPseudometric_of_int 7 disjointWitnessD7Int 12 disjointWitnessD7 (by decide)
      disjointWitnessD7_eq_int (by decide) (by decide) (by decide) (by decide)
  have hPtol : IsPtolemaic 7 disjointWitnessD7 :=
    isPtolemaic_of_int 7 disjointWitnessD7Int 12 disjointWitnessD7 (by decide)
      disjointWitnessD7_eq_int (by decide)
  have hSc1 : graphScore 7 disjointK4K3 disjointWitnessD7 = 25 / 4 := by
    dsimp [graphScore]
    simp only [sumFin7_eq, disjointK4K3, disjointWitnessD7]
    simp (config := { decide := true })
    grind
  have hSc2 : graphScore 7 weightedK4K3_3_4 disjointWitnessD7 = 21 := by
    dsimp [graphScore]
    simp only [sumFin7_eq, weightedK4K3_3_4, disjointWitnessD7]
    simp (config := { decide := true })
    grind
  refine ⟨⟨hPseudo, hPtol, hMass⟩, hSc1, hSc2, ?_, ?_⟩
  · intro d hDiag hMd
    obtain ⟨hb4, hb3⟩ := disjointK4K3_component_bounds d hDiag hMd
    dsimp [graphScore]
    simp only [sumFin7_eq, disjointK4K3, weightedK4K3_3_4]
    simp (config := { decide := true }) at hb4 hb3 ⊢
    constructor <;> grind
  · intro d hTrip
    have hL1 := disjointK4K3_L3_upper_bound d hTrip
    have hL2 := weightedK4K3_3_4_L3_upper_bound d hTrip
    constructor <;> grind

/-! ## 3. Three-Way Strict CAT(0) Separation on `K_4 ⊔ K_3` -/

def coneWitness65_72_97 (i j : Fin 7) : Rat :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 2 / 3
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 48 / 65
  else 97 / 195

def coneWitness65_72_97Int (i j : Fin 7) : Int :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 130
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 144
  else 97

theorem coneWitness65_72_97_eq_int (i j : Fin 7) :
    coneWitness65_72_97 i j = (coneWitness65_72_97Int i j : Rat) / (195 : Rat) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 := by omega
  (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    dsimp [coneWitness65_72_97, coneWitness65_72_97Int] <;>
    (try simp (config := { decide := true })) <;> (try push_cast) <;> try grind

theorem coneWitness65_72_97_sos (u : Fin 7 → Rat) :
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩; let u6 := u ⟨6, by omega⟩
    let A := u0 + u1 + u2 + u3
    let B := u4 + u5 + u6
    let S := sumFin 7 u
    S * S - 2 * sumFin 7 (fun i => sumFin 7 (fun j => u i * u j * coneWitness65_72_97 i j)) =
      (2 / 195 : Rat) * (A * B) + (3 / 195 : Rat) * (B * B) +
      (4 / 3 : Rat) * ((u0 - A / 4) * (u0 - A / 4) + (u1 - A / 4) * (u1 - A / 4) +
                       (u2 - A / 4) * (u2 - A / 4) + (u3 - A / 4) * (u3 - A / 4)) +
      (96 / 65 : Rat) * ((u4 - B / 3) * (u4 - B / 3) + (u5 - B / 3) * (u5 - B / 3) +
                         (u6 - B / 3) * (u6 - B / 3)) := by
  simp only [sumFin7_eq, coneWitness65_72_97]
  simp (config := { decide := true })
  grind

theorem disjointK4K3_cat0_cone_exceeds_L3 :
    IsAdmissible 7 coneWitness65_72_97 ∧
    IsBergNikolaev 7 coneWitness65_72_97 ∧
    graphScore 7 disjointK4K3 coneWitness65_72_97 = 404 / 65 ∧
    (49 / 8 : Rat) < graphScore 7 disjointK4K3 coneWitness65_72_97 := by
  have hMass : IsMassAdmissible 7 coneWitness65_72_97 := by
    intro u hu
    have hId := coneWitness65_72_97_sos u
    dsimp only at hId
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩; let u6 := u ⟨6, by omega⟩
    let A := u0 + u1 + u2 + u3; let B := u4 + u5 + u6
    have hA : 0 ≤ A := by have := hu ⟨0, by omega⟩; have := hu ⟨1, by omega⟩; have := hu ⟨2, by omega⟩; have := hu ⟨3, by omega⟩; grind
    have hB : 0 ≤ B := by have := hu ⟨4, by omega⟩; have := hu ⟨5, by omega⟩; have := hu ⟨6, by omega⟩; grind
    have hAB := Rat.mul_nonneg (a := (2 / 195 : Rat)) (by grind) (Rat.mul_nonneg hA hB)
    have hBB := Rat.mul_nonneg (a := (3 / 195 : Rat)) (by grind) (rat_sq_nonneg B)
    have s0 := rat_sq_nonneg (u0 - A / 4); have s1 := rat_sq_nonneg (u1 - A / 4)
    have s2 := rat_sq_nonneg (u2 - A / 4); have s3 := rat_sq_nonneg (u3 - A / 4)
    have s4 := rat_sq_nonneg (u4 - B / 3); have s5 := rat_sq_nonneg (u5 - B / 3); have s6 := rat_sq_nonneg (u6 - B / 3)
    have m4 := Rat.mul_nonneg (a := (4 / 3 : Rat)) (by grind) (by grind : 0 ≤ (u0 - A / 4) * (u0 - A / 4) + (u1 - A / 4) * (u1 - A / 4) + (u2 - A / 4) * (u2 - A / 4) + (u3 - A / 4) * (u3 - A / 4))
    have m3 := Rat.mul_nonneg (a := (96 / 65 : Rat)) (by grind) (by grind : 0 ≤ (u4 - B / 3) * (u4 - B / 3) + (u5 - B / 3) * (u5 - B / 3) + (u6 - B / 3) * (u6 - B / 3))
    grind
  have hPseudo : IsPseudometric 7 coneWitness65_72_97 :=
    isPseudometric_of_int 7 coneWitness65_72_97Int 195 coneWitness65_72_97 (by decide)
      coneWitness65_72_97_eq_int (by decide) (by decide) (by decide) (by decide)
  have hPtol : IsPtolemaic 7 coneWitness65_72_97 :=
    isPtolemaic_of_int 7 coneWitness65_72_97Int 195 coneWitness65_72_97 (by decide)
      coneWitness65_72_97_eq_int (by decide)
  have hBN : IsBergNikolaev 7 coneWitness65_72_97 :=
    isBergNikolaev_of_int 7 coneWitness65_72_97Int 195 coneWitness65_72_97 (by decide)
      coneWitness65_72_97_eq_int (by decide)
  have hSc : graphScore 7 disjointK4K3 coneWitness65_72_97 = 404 / 65 := by
    dsimp [graphScore]
    simp only [sumFin7_eq, disjointK4K3, coneWitness65_72_97]
    simp (config := { decide := true })
    grind
  exact ⟨⟨hPseudo, hPtol, hMass⟩, hBN, hSc, by rw [hSc]; grind⟩

def coneWitness336_377_505 (i j : Fin 7) : Rat :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 1120 / 1681
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 3770 / 5043
  else 2525 / 5043

def coneWitness336_377_505Int (i j : Fin 7) : Int :=
  if i = j then 0
  else if i.val < 4 ∧ j.val < 4 then 3360
  else if i.val ≥ 4 ∧ j.val ≥ 4 then 3770
  else 2525

theorem coneWitness336_377_505_eq_int (i j : Fin 7) :
    coneWitness336_377_505 i j = (coneWitness336_377_505Int i j : Rat) / (5043 : Rat) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  have hi : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 := by omega
  have hj : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 := by omega
  (rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    (rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    dsimp [coneWitness336_377_505, coneWitness336_377_505Int] <;>
    (try simp (config := { decide := true })) <;> (try push_cast) <;> try grind

theorem coneWitness336_377_505_sos (u : Fin 7 → Rat) :
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩; let u6 := u ⟨6, by omega⟩
    let A := u0 + u1 + u2 + u3
    let B := u4 + u5 + u6
    let S := sumFin 7 u
    S * S - 2 * sumFin 7 (fun i => sumFin 7 (fun j => u i * u j * coneWitness336_377_505 i j)) =
      ((3 * A - 7 * B) * (3 * A - 7 * B)) / 15129 +
      (2240 / 1681 : Rat) * ((u0 - A / 4) * (u0 - A / 4) + (u1 - A / 4) * (u1 - A / 4) +
                             (u2 - A / 4) * (u2 - A / 4) + (u3 - A / 4) * (u3 - A / 4)) +
      (7540 / 5043 : Rat) * ((u4 - B / 3) * (u4 - B / 3) + (u5 - B / 3) * (u5 - B / 3) +
                             (u6 - B / 3) * (u6 - B / 3)) := by
  simp only [sumFin7_eq, coneWitness336_377_505]
  simp (config := { decide := true })
  grind

theorem disjointK4K3_cat0_cone_336_377_505 :
    IsAdmissible 7 coneWitness336_377_505 ∧
    IsBergNikolaev 7 coneWitness336_377_505 ∧
    graphScore 7 disjointK4K3 coneWitness336_377_505 = 10490 / 1681 ∧
    (404 / 65 : Rat) < graphScore 7 disjointK4K3 coneWitness336_377_505 := by
  have hMass : IsMassAdmissible 7 coneWitness336_377_505 := by
    intro u _hu
    have hId := coneWitness336_377_505_sos u
    dsimp only at hId
    let u0 := u ⟨0, by omega⟩; let u1 := u ⟨1, by omega⟩; let u2 := u ⟨2, by omega⟩; let u3 := u ⟨3, by omega⟩
    let u4 := u ⟨4, by omega⟩; let u5 := u ⟨5, by omega⟩; let u6 := u ⟨6, by omega⟩
    let A := u0 + u1 + u2 + u3; let B := u4 + u5 + u6
    have sAB := rat_sq_nonneg (3 * A - 7 * B)
    have s0 := rat_sq_nonneg (u0 - A / 4); have s1 := rat_sq_nonneg (u1 - A / 4)
    have s2 := rat_sq_nonneg (u2 - A / 4); have s3 := rat_sq_nonneg (u3 - A / 4)
    have s4 := rat_sq_nonneg (u4 - B / 3); have s5 := rat_sq_nonneg (u5 - B / 3); have s6 := rat_sq_nonneg (u6 - B / 3)
    have m4 := Rat.mul_nonneg (a := (2240 / 1681 : Rat)) (by grind) (by grind : 0 ≤ (u0 - A / 4) * (u0 - A / 4) + (u1 - A / 4) * (u1 - A / 4) + (u2 - A / 4) * (u2 - A / 4) + (u3 - A / 4) * (u3 - A / 4))
    have m3 := Rat.mul_nonneg (a := (7540 / 5043 : Rat)) (by grind) (by grind : 0 ≤ (u4 - B / 3) * (u4 - B / 3) + (u5 - B / 3) * (u5 - B / 3) + (u6 - B / 3) * (u6 - B / 3))
    grind
  have hPseudo : IsPseudometric 7 coneWitness336_377_505 :=
    isPseudometric_of_int 7 coneWitness336_377_505Int 5043 coneWitness336_377_505 (by decide)
      coneWitness336_377_505_eq_int (by decide) (by decide) (by decide) (by decide)
  have hPtol : IsPtolemaic 7 coneWitness336_377_505 :=
    isPtolemaic_of_int 7 coneWitness336_377_505Int 5043 coneWitness336_377_505 (by decide)
      coneWitness336_377_505_eq_int (by decide)
  have hBN : IsBergNikolaev 7 coneWitness336_377_505 :=
    isBergNikolaev_of_int 7 coneWitness336_377_505Int 5043 coneWitness336_377_505 (by decide)
      coneWitness336_377_505_eq_int (by decide)
  have hSc : graphScore 7 disjointK4K3 coneWitness336_377_505 = 10490 / 1681 := by
    dsimp [graphScore]
    simp only [sumFin7_eq, disjointK4K3, coneWitness336_377_505]
    simp (config := { decide := true })
    grind
  exact ⟨⟨hPseudo, hPtol, hMass⟩, hBN, hSc, by rw [hSc]; grind⟩

theorem disjointWitnessD7_violates_berg_nikolaev :
    ¬ IsBergNikolaev 7 disjointWitnessD7 := by
  intro hBN
  have h := hBN ⟨0, by omega⟩ ⟨4, by omega⟩ ⟨1, by omega⟩ ⟨5, by omega⟩
  dsimp [disjointWitnessD7] at h
  simp (config := { decide := true }) at h
  grind

theorem disjointK4K3_berg_nikolaev_box_and_sym_gap :
    (∀ d : Fin 7 → Fin 7 → Rat,
      IsPseudometric 7 d → IsBergNikolaev 7 d → IsMassAdmissible 7 d →
      (∀ i a : Fin 7, i.val < 4 → 4 ≤ a.val → (23 / 48 : Rat) ≤ d i a ∧ d i a ≤ 25 / 48) →
      graphScore 7 disjointK4K3 d ≤ 3397 / 544) ∧
    (∀ d : Fin 7 → Fin 7 → Rat,
      IsPseudometric 7 d → IsBergNikolaev 7 d → IsMassAdmissible 7 d →
      (∀ i j : Fin 7, i ≠ j → i.val < 4 → j.val < 4 → d i j = d 0 1) →
      (∀ a b : Fin 7, a ≠ b → 4 ≤ a.val → 4 ≤ b.val → d a b = d 4 5) →
      (∀ i a : Fin 7, i.val < 4 → 4 ≤ a.val → d i a = d 0 4) →
      graphScore 7 disjointK4K3 d ≤ 3397 / 544) ∧
    ((3397 / 544 : Rat) < 25 / 4) := by
  have hHelperBox : ∀ d : Fin 7 → Fin 7 → Rat,
      IsPseudometric 7 d → IsBergNikolaev 7 d → IsMassAdmissible 7 d →
      (∀ i a : Fin 7, i.val < 4 → 4 ≤ a.val → (23 / 48 : Rat) ≤ d i a ∧ d i a ≤ 25 / 48) →
      graphScore 7 disjointK4K3 d ≤ 3397 / 544 := by
    intro d ⟨hDiag, _hNonneg, hSym, _hTri⟩ hBN hMass hBox
    obtain ⟨hb4, _hb3⟩ := disjointK4K3_component_bounds d hDiag hMass
    let u0 : Fin 7 → Rat := fun i => if i.val < 4 then 3 else 4
    have hM0 := hMass u0 (fun i => by dsimp [u0]; split <;> grind)
    simp only [sumFin7_eq, u0] at hM0
    simp (config := { decide := true }) [hDiag] at hM0
    have s01 := hSym 1 0; have s02 := hSym 2 0
    have s03 := hSym 3 0; have s12 := hSym 2 1
    have s13 := hSym 3 1; have s23 := hSym 3 2
    have s45 := hSym 5 4; have s46 := hSym 6 4
    have s56 := hSym 6 5
    have c04 := hSym 4 0; have c05 := hSym 5 0; have c06 := hSym 6 0
    have c14 := hSym 4 1; have c15 := hSym 5 1; have c16 := hSym 6 1
    have c24 := hSym 4 2; have c25 := hSym 5 2; have c26 := hSym 6 2
    have c34 := hSym 4 3; have c35 := hSym 5 3; have c36 := hSym 6 3
    have qCross : ∀ i a : Fin 7, i.val < 4 → 4 ≤ a.val → d i a * d i a ≤ d i a - 575 / 2304 := by
      intro i a hi ha
      obtain ⟨hl, hu⟩ := hBox i a hi ha
      have hprod := Rat.mul_nonneg (a := d i a - 23 / 48) (b := 25 / 48 - d i a) (by grind) (by grind)
      grind
    have qc04 := qCross 0 4 (by decide) (by decide)
    have qc05 := qCross 0 5 (by decide) (by decide)
    have qc06 := qCross 0 6 (by decide) (by decide)
    have qc14 := qCross 1 4 (by decide) (by decide)
    have qc15 := qCross 1 5 (by decide) (by decide)
    have qc16 := qCross 1 6 (by decide) (by decide)
    have qc24 := qCross 2 4 (by decide) (by decide)
    have qc25 := qCross 2 5 (by decide) (by decide)
    have qc26 := qCross 2 6 (by decide) (by decide)
    have qc34 := qCross 3 4 (by decide) (by decide)
    have qc35 := qCross 3 5 (by decide) (by decide)
    have qc36 := qCross 3 6 (by decide) (by decide)
    have sq01 := rat_sq_nonneg (d 0 1 - 2 / 3)
    have sq02 := rat_sq_nonneg (d 0 2 - 2 / 3)
    have sq03 := rat_sq_nonneg (d 0 3 - 2 / 3)
    have sq12 := rat_sq_nonneg (d 1 2 - 2 / 3)
    have sq13 := rat_sq_nonneg (d 1 3 - 2 / 3)
    have sq23 := rat_sq_nonneg (d 2 3 - 2 / 3)
    have sq45 := rat_sq_nonneg (d 4 5 - 3 / 4)
    have sq46 := rat_sq_nonneg (d 4 6 - 3 / 4)
    have sq56 := rat_sq_nonneg (d 5 6 - 3 / 4)
    have bn01_45 := hBN 0 4 1 5
    have bn01_46 := hBN 0 4 1 6
    have bn01_56 := hBN 0 5 1 6
    have bn02_45 := hBN 0 4 2 5
    have bn02_46 := hBN 0 4 2 6
    have bn02_56 := hBN 0 5 2 6
    have bn03_45 := hBN 0 4 3 5
    have bn03_46 := hBN 0 4 3 6
    have bn03_56 := hBN 0 5 3 6
    have bn12_45 := hBN 1 4 2 5
    have bn12_46 := hBN 1 4 2 6
    have bn12_56 := hBN 1 5 2 6
    have bn13_45 := hBN 1 4 3 5
    have bn13_46 := hBN 1 4 3 6
    have bn13_56 := hBN 1 5 3 6
    have bn23_45 := hBN 2 4 3 5
    have bn23_46 := hBN 2 4 3 6
    have bn23_56 := hBN 2 5 3 6
    dsimp [graphScore]
    simp only [sumFin7_eq, disjointK4K3]
    simp (config := { decide := true }) at hb4 ⊢
    grind
  refine ⟨hHelperBox, ?_, by grind⟩
  intro d hPseudo hBN hMass hEq4 hEq3 hEqX
  let dx := d 0 4
  by_cases hLow : dx < 23 / 48
  · obtain ⟨hDiag, hNonneg, hSym, _⟩ := hPseudo
    obtain ⟨hb4, _⟩ := disjointK4K3_component_bounds d hDiag hMass
    let d4 := d 0 1
    let d3 := d 4 5
    have hd4_le : d4 ≤ 2 / 3 := by
      have e10 := hEq4 1 0 (by decide) (by decide) (by decide)
      have e02 := hEq4 0 2 (by decide) (by decide) (by decide)
      have e20 := hEq4 2 0 (by decide) (by decide) (by decide)
      have e03 := hEq4 0 3 (by decide) (by decide) (by decide)
      have e30 := hEq4 3 0 (by decide) (by decide) (by decide)
      have e12 := hEq4 1 2 (by decide) (by decide) (by decide)
      have e21 := hEq4 2 1 (by decide) (by decide) (by decide)
      have e13 := hEq4 1 3 (by decide) (by decide) (by decide)
      have e31 := hEq4 3 1 (by decide) (by decide) (by decide)
      have e23 := hEq4 2 3 (by decide) (by decide) (by decide)
      have e32 := hEq4 3 2 (by decide) (by decide) (by decide)
      simp (config := { decide := true }) at hb4
      dsimp [d4]; grind
    have hbn0 := hBN 0 4 1 5
    have ex1 := hEqX 1 4 (by decide) (by decide)
    have ex2 := hEqX 1 5 (by decide) (by decide)
    have ex3 := hEqX 0 5 (by decide) (by decide)
    have sy1 := hSym 4 1
    have sy2 := hSym 5 0
    have hdx0 : 0 ≤ dx := hNonneg 0 4
    have hdx_sq : dx * dx ≤ (23 / 48 : Rat) * (23 / 48) := by
      have hp := Rat.mul_nonneg (a := (23 / 48 : Rat) - dx) (b := dx + 23 / 48) (by grind) (by grind)
      grind
    have sq4 := rat_sq_nonneg (d4 - 2 / 3)
    have sq3 := rat_sq_nonneg (d3 - 3 / 4)
    have hScEq : graphScore 7 disjointK4K3 d = 6 * d4 + 3 * d3 := by
      dsimp [graphScore]
      simp only [sumFin7_eq, disjointK4K3]
      have e10 := hEq4 1 0 (by decide) (by decide) (by decide)
      have e02 := hEq4 0 2 (by decide) (by decide) (by decide)
      have e20 := hEq4 2 0 (by decide) (by decide) (by decide)
      have e03 := hEq4 0 3 (by decide) (by decide) (by decide)
      have e30 := hEq4 3 0 (by decide) (by decide) (by decide)
      have e12 := hEq4 1 2 (by decide) (by decide) (by decide)
      have e21 := hEq4 2 1 (by decide) (by decide) (by decide)
      have e13 := hEq4 1 3 (by decide) (by decide) (by decide)
      have e31 := hEq4 3 1 (by decide) (by decide) (by decide)
      have e23 := hEq4 2 3 (by decide) (by decide) (by decide)
      have e32 := hEq4 3 2 (by decide) (by decide) (by decide)
      have f54 := hEq3 5 4 (by decide) (by decide) (by decide)
      have f46 := hEq3 4 6 (by decide) (by decide) (by decide)
      have f64 := hEq3 6 4 (by decide) (by decide) (by decide)
      have f56 := hEq3 5 6 (by decide) (by decide) (by decide)
      have f65 := hEq3 6 5 (by decide) (by decide) (by decide)
      simp (config := { decide := true })
      dsimp [d4, d3]; grind
    rw [hScEq]
    dsimp [dx, d4, d3] at *; grind
  · by_cases hHigh : (25 / 48 : Rat) < dx
    · obtain ⟨hDiag, _, hSym, _⟩ := hPseudo
      obtain ⟨hb4, _⟩ := disjointK4K3_component_bounds d hDiag hMass
      let u0 : Fin 7 → Rat := fun i => if i.val < 4 then 3 else 4
      have hM0 := hMass u0 (fun i => by dsimp [u0]; split <;> grind)
      simp only [sumFin7_eq, u0] at hM0
      simp (config := { decide := true }) [hDiag] at hM0
      have x04 := hEqX 0 4 (by decide) (by decide)
      have x05 := hEqX 0 5 (by decide) (by decide)
      have x06 := hEqX 0 6 (by decide) (by decide)
      have x14 := hEqX 1 4 (by decide) (by decide)
      have x15 := hEqX 1 5 (by decide) (by decide)
      have x16 := hEqX 1 6 (by decide) (by decide)
      have x24 := hEqX 2 4 (by decide) (by decide)
      have x25 := hEqX 2 5 (by decide) (by decide)
      have x26 := hEqX 2 6 (by decide) (by decide)
      have x34 := hEqX 3 4 (by decide) (by decide)
      have x35 := hEqX 3 5 (by decide) (by decide)
      have x36 := hEqX 3 6 (by decide) (by decide)
      have c04 := hSym 4 0; have c05 := hSym 5 0; have c06 := hSym 6 0
      have c14 := hSym 4 1; have c15 := hSym 5 1; have c16 := hSym 6 1
      have c24 := hSym 4 2; have c25 := hSym 5 2; have c26 := hSym 6 2
      have c34 := hSym 4 3; have c35 := hSym 5 3; have c36 := hSym 6 3
      dsimp [graphScore]
      simp only [sumFin7_eq, disjointK4K3]
      simp (config := { decide := true }) at hb4 ⊢
      dsimp [dx] at *; grind
    · apply hHelperBox d hPseudo hBN hMass
      intro i a hi ha
      rw [hEqX i a hi ha]
      exact ⟨by grind, by grind⟩

end PtolemaicTripodThresholds
