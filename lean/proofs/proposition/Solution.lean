import Mathlib
import Target

private abbrev A3B8.Tuple := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3

private def A3B8.mkStrat (t : A3B8.Tuple) : SymmetricMerminStrategy 3 :=
  (fun x => if x = 0 then t.1 else t.2.1,
   fun y => if y = 0 then t.2.2.1 else t.2.2.2.1,
   fun z => if z = 0 then t.2.2.2.2.1 else t.2.2.2.2.2)

private def A3B8.toTuple (s : SymmetricMerminStrategy 3) : A3B8.Tuple :=
  (s.1 0, s.1 1, s.2.1 0, s.2.1 1, s.2.2 0, s.2.2 1)

private def A3B8.valZ (t : A3B8.Tuple) : ℤ :=
  let a0 := t.1.val; let a1 := t.2.1.val
  let b0 := t.2.2.1.val; let b1 := t.2.2.2.1.val
  let c0 := t.2.2.2.2.1.val; let c1 := t.2.2.2.2.2.val
  symmetricMerminCoefficient 3 0 (a0 + b0 + c0) +
  symmetricMerminCoefficient 3 1 (a0 + b0 + c1) +
  symmetricMerminCoefficient 3 1 (a0 + b1 + c0) +
  symmetricMerminCoefficient 3 2 (a0 + b1 + c1) +
  symmetricMerminCoefficient 3 1 (a1 + b0 + c0) +
  symmetricMerminCoefficient 3 2 (a1 + b0 + c1) +
  symmetricMerminCoefficient 3 2 (a1 + b1 + c0) +
  symmetricMerminCoefficient 3 3 (a1 + b1 + c1)

private lemma A3B8.valZ_ge_two : ∀ t : A3B8.Tuple, 2 ≤ A3B8.valZ t := by
  rintro ⟨a0, a1, b0, b1, c0, c1⟩
  fin_cases a0 <;> fin_cases a1 <;> revert b0 b1 c0 c1 <;> decide

private lemma A3B8.val_vertex (s : SymmetricMerminStrategy 3) :
    symmetricMerminValue 3 (symmetricMerminVertex 3 s) = (A3B8.valZ (A3B8.toTuple s) : ℝ) := by
  unfold symmetricMerminValue symmetricMerminVertex A3B8.valZ A3B8.toTuple
  have hinner : ∀ (x y z : Fin 2),
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        (symmetricMerminCoefficient 3 (x.val + y.val + z.val) (a.val + b.val + c.val) : ℝ) *
          (if s.1 x = a ∧ s.2.1 y = b ∧ s.2.2 z = c then (1 : ℝ) else 0) =
      (symmetricMerminCoefficient 3 (x.val + y.val + z.val)
        ((s.1 x).val + (s.2.1 y).val + (s.2.2 z).val) : ℝ) := by
    intro x y z
    rw [Finset.sum_eq_single (s.1 x)]
    · rw [Finset.sum_eq_single (s.2.1 y)]
      · rw [Finset.sum_eq_single (s.2.2 z)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        apply Finset.sum_eq_zero; intro c _; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      apply Finset.sum_eq_zero; intro c _; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]
  push_cast
  ring

private noncomputable def A3B8.valLin : SymmetricMerminBehaviour 3 →ₗ[ℝ] ℝ where
  toFun := symmetricMerminValue 3
  map_add' p q := by
    unfold symmetricMerminValue
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r p := by
    unfold symmetricMerminValue
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum, mul_left_comm r]

private lemma A3B8.val_ge_two (p : SymmetricMerminBehaviour 3)
    (hp : p ∈ symmetricMerminLocalPolytope 3) : 2 ≤ symmetricMerminValue 3 p := by
  have hconv : Convex ℝ {q : SymmetricMerminBehaviour 3 | 2 ≤ A3B8.valLin q} := by
    intro q1 hq1 q2 hq2 a b ha hb hab
    change 2 ≤ A3B8.valLin (a • q1 + b • q2)
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    change 2 ≤ A3B8.valLin q1 at hq1
    change 2 ≤ A3B8.valLin q2 at hq2
    nlinarith
  have hsub : Set.range (symmetricMerminVertex 3) ⊆ {q | 2 ≤ A3B8.valLin q} := by
    rintro _ ⟨s, rfl⟩
    change 2 ≤ symmetricMerminValue 3 (symmetricMerminVertex 3 s)
    rw [A3B8.val_vertex]
    exact_mod_cast A3B8.valZ_ge_two (A3B8.toTuple s)
  exact convexHull_min hsub hconv hp

private def A3B8.partyW (x : Fin 2) (a : Fin 3) (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => if a = 2 then 1 else 0
  | 1 => if x = 0 then (if a = 0 then 1 else if a = 2 then -1 else 0) else 0
  | 2 => if x = 0 then (if a = 1 then 1 else if a = 2 then -1 else 0) else 0
  | 3 => if x = 1 then (if a = 0 then 1 else if a = 2 then -1 else 0) else 0
  | _ => if x = 1 then (if a = 1 then 1 else if a = 2 then -1 else 0) else 0

private def A3B8.partyC (f : Fin 2 → Fin 3) (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => if f 0 = 0 then 1 else 0
  | 2 => if f 0 = 1 then 1 else 0
  | 3 => if f 1 = 0 then 1 else 0
  | _ => if f 1 = 1 then 1 else 0

private lemma A3B8.party_dot (f : Fin 2 → Fin 3) (x : Fin 2) (a : Fin 3) :
    ∑ i : Fin 5, A3B8.partyW x a i * A3B8.partyC f i = if f x = a then 1 else 0 := by
  rw [Fin.sum_univ_five]
  fin_cases x
  · generalize h0 : f 0 = v0
    fin_cases a <;> fin_cases v0 <;>
      simp [A3B8.partyW, A3B8.partyC, h0]
  · generalize h1 : f 1 = v1
    fin_cases a <;> fin_cases v1 <;>
      simp [A3B8.partyW, A3B8.partyC, h1]

private def A3B8.paramMap : (Fin 5 × Fin 5 × Fin 5 → ℝ) →ₗ[ℝ] SymmetricMerminBehaviour 3 where
  toFun u q :=
    ∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
      A3B8.partyW q.1.1 q.2.1 i * A3B8.partyW q.1.2.1 q.2.2.1 j *
        A3B8.partyW q.1.2.2 q.2.2.2 k * u (i, j, k)
  map_add' u v := by
    funext q; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r u := by
    funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum, mul_left_comm r]

private def A3B8.stratParam (s : SymmetricMerminStrategy 3) : Fin 5 × Fin 5 × Fin 5 → ℝ :=
  fun ijk => A3B8.partyC s.1 ijk.1 * A3B8.partyC s.2.1 ijk.2.1 * A3B8.partyC s.2.2 ijk.2.2

private lemma A3B8.paramMap_stratParam (s : SymmetricMerminStrategy 3) :
    A3B8.paramMap (A3B8.stratParam s) = symmetricMerminVertex 3 s := by
  funext ⟨⟨x, y, z⟩, ⟨a, b, c⟩⟩
  simp only [A3B8.paramMap, LinearMap.coe_mk, AddHom.coe_mk, A3B8.stratParam, symmetricMerminVertex]
  have hfact :
      (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
        A3B8.partyW x a i * A3B8.partyW y b j * A3B8.partyW z c k *
          (A3B8.partyC s.1 i * A3B8.partyC s.2.1 j * A3B8.partyC s.2.2 k)) =
      (∑ i : Fin 5, A3B8.partyW x a i * A3B8.partyC s.1 i) *
      (∑ j : Fin 5, A3B8.partyW y b j * A3B8.partyC s.2.1 j) *
      (∑ k : Fin 5, A3B8.partyW z c k * A3B8.partyC s.2.2 k) := by
    calc (∑ i : Fin 5, ∑ j : Fin 5, ∑ k : Fin 5,
            A3B8.partyW x a i * A3B8.partyW y b j * A3B8.partyW z c k *
              (A3B8.partyC s.1 i * A3B8.partyC s.2.1 j * A3B8.partyC s.2.2 k))
        = ∑ i : Fin 5, (A3B8.partyW x a i * A3B8.partyC s.1 i) *
            ((∑ j : Fin 5, A3B8.partyW y b j * A3B8.partyC s.2.1 j) *
              (∑ k : Fin 5, A3B8.partyW z c k * A3B8.partyC s.2.2 k)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ = (∑ i : Fin 5, A3B8.partyW x a i * A3B8.partyC s.1 i) *
            (∑ j : Fin 5, A3B8.partyW y b j * A3B8.partyC s.2.1 j) *
            (∑ k : Fin 5, A3B8.partyW z c k * A3B8.partyC s.2.2 k) := by
          rw [← Finset.sum_mul, mul_assoc]
  rw [hfact, A3B8.party_dot, A3B8.party_dot, A3B8.party_dot]
  by_cases h1 : s.1 x = a <;> by_cases h2 : s.2.1 y = b <;> by_cases h3 : s.2.2 z = c <;>
    simp [h1, h2, h3]

private lemma A3B8.finrank_polytope_le :
    Module.finrank ℝ (vectorSpan ℝ (symmetricMerminLocalPolytope 3)) ≤ 124 := by
  have hvsp : vectorSpan ℝ (symmetricMerminLocalPolytope 3) ≤
      vectorSpan ℝ (Set.range (symmetricMerminVertex 3)) := by
    have hsub : symmetricMerminLocalPolytope 3 ⊆ (affineSpan ℝ (Set.range (symmetricMerminVertex 3)) : Set _) :=
      convexHull_min (subset_affineSpan ℝ _) (AffineSubspace.convex _)
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p1, hp1, p2, hp2, rfl⟩
    rw [← direction_affineSpan (k := ℝ) (s := Set.range (symmetricMerminVertex 3))]
    exact AffineSubspace.vsub_mem_direction (hsub hp1) (hsub hp2)
  let eval0 : (Fin 5 × Fin 5 × Fin 5 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (0, 0, 0)
  let U0 : Submodule ℝ (Fin 5 × Fin 5 × Fin 5 → ℝ) := LinearMap.ker eval0
  have hle : vectorSpan ℝ (Set.range (symmetricMerminVertex 3)) ≤ U0.map A3B8.paramMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨s1, rfl⟩, _, ⟨s2, rfl⟩, rfl⟩
    refine ⟨A3B8.stratParam s1 - A3B8.stratParam s2, ?_, ?_⟩
    · show eval0 (A3B8.stratParam s1 - A3B8.stratParam s2) = 0
      simp [eval0, A3B8.stratParam, A3B8.partyC]
    · rw [map_sub, A3B8.paramMap_stratParam, A3B8.paramMap_stratParam]
      rfl
  have hU0 : Module.finrank ℝ U0 = 124 := by
    have hsurj : LinearMap.range eval0 = ⊤ := by
      rw [eq_top_iff]
      intro r _
      exact ⟨fun _ => r, rfl⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker eval0
    rw [hsurj, finrank_top, Module.finrank_self] at hrn
    have htot : Module.finrank ℝ (Fin 5 × Fin 5 × Fin 5 → ℝ) = 125 := by
      simp [Fintype.card_prod]
    dsimp only [U0]
    omega
  calc Module.finrank ℝ (vectorSpan ℝ (symmetricMerminLocalPolytope 3))
      ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range (symmetricMerminVertex 3))) :=
        Submodule.finrank_mono hvsp
    _ ≤ Module.finrank ℝ (U0.map A3B8.paramMap) := Submodule.finrank_mono hle
    _ ≤ Module.finrank ℝ U0 := Submodule.finrank_map_le _ _
    _ = 124 := hU0

private def A3B8.baseTuple : A3B8.Tuple := (0, 0, 0, 0, 0, 0)
private def A3B8.nonTightTuple : A3B8.Tuple := (0, 0, 0, 0, 0, 1)

private def A3B8.chosenTuple (i : Fin 123) : A3B8.Tuple :=
  match i.val with
  | 0 => (0, 0, 0, 0, 1, 0)
  | 1 => (0, 0, 0, 0, 2, 0)
  | 2 => (0, 0, 0, 1, 2, 0)
  | 3 => (0, 0, 0, 1, 2, 2)
  | 4 => (0, 0, 0, 2, 1, 0)
  | 5 => (0, 0, 0, 2, 1, 1)
  | 6 => (0, 0, 1, 0, 0, 0)
  | 7 => (0, 0, 1, 0, 0, 2)
  | 8 => (0, 0, 1, 1, 0, 2)
  | 9 => (0, 0, 1, 1, 1, 2)
  | 10 => (0, 0, 1, 1, 2, 2)
  | 11 => (0, 0, 1, 2, 1, 1)
  | 12 => (0, 0, 1, 2, 1, 2)
  | 13 => (0, 0, 2, 0, 0, 0)
  | 14 => (0, 0, 2, 0, 0, 1)
  | 15 => (0, 0, 2, 1, 2, 1)
  | 16 => (0, 0, 2, 1, 2, 2)
  | 17 => (0, 0, 2, 2, 0, 1)
  | 18 => (0, 0, 2, 2, 1, 1)
  | 19 => (0, 0, 2, 2, 2, 1)
  | 20 => (0, 1, 0, 0, 2, 0)
  | 21 => (0, 1, 0, 0, 2, 2)
  | 22 => (0, 1, 0, 1, 1, 0)
  | 23 => (0, 1, 0, 1, 1, 2)
  | 24 => (0, 1, 0, 1, 2, 0)
  | 25 => (0, 1, 0, 2, 1, 0)
  | 26 => (0, 1, 0, 2, 1, 2)
  | 27 => (0, 1, 1, 0, 0, 1)
  | 28 => (0, 1, 1, 0, 0, 2)
  | 29 => (0, 1, 1, 1, 1, 1)
  | 30 => (0, 1, 1, 1, 1, 2)
  | 31 => (0, 1, 1, 2, 0, 1)
  | 32 => (0, 1, 1, 2, 0, 2)
  | 33 => (0, 1, 2, 0, 0, 0)
  | 34 => (0, 1, 2, 0, 0, 1)
  | 35 => (0, 1, 2, 0, 2, 0)
  | 36 => (0, 2, 0, 0, 1, 0)
  | 37 => (0, 2, 0, 0, 1, 1)
  | 38 => (0, 2, 0, 1, 1, 0)
  | 39 => (0, 2, 0, 1, 1, 2)
  | 40 => (0, 2, 0, 2, 1, 1)
  | 41 => (0, 2, 0, 2, 1, 2)
  | 42 => (0, 2, 1, 0, 0, 0)
  | 43 => (0, 2, 1, 0, 0, 1)
  | 44 => (0, 2, 1, 1, 0, 0)
  | 45 => (0, 2, 1, 1, 0, 2)
  | 46 => (0, 2, 1, 2, 0, 1)
  | 47 => (0, 2, 2, 0, 2, 0)
  | 48 => (0, 2, 2, 0, 2, 1)
  | 49 => (0, 2, 2, 1, 2, 0)
  | 50 => (0, 2, 2, 1, 2, 2)
  | 51 => (0, 2, 2, 2, 2, 1)
  | 52 => (1, 0, 0, 0, 0, 0)
  | 53 => (1, 0, 0, 0, 0, 2)
  | 54 => (1, 0, 0, 1, 0, 1)
  | 55 => (1, 0, 0, 1, 0, 2)
  | 56 => (1, 0, 0, 2, 0, 0)
  | 57 => (1, 0, 0, 2, 0, 1)
  | 58 => (1, 0, 1, 0, 2, 0)
  | 59 => (1, 0, 1, 0, 2, 2)
  | 60 => (1, 0, 1, 1, 2, 1)
  | 61 => (1, 0, 1, 1, 2, 2)
  | 62 => (1, 0, 1, 2, 2, 0)
  | 63 => (1, 0, 2, 0, 1, 0)
  | 64 => (1, 0, 2, 0, 1, 2)
  | 65 => (1, 0, 2, 1, 1, 1)
  | 66 => (1, 0, 2, 1, 1, 2)
  | 67 => (1, 0, 2, 2, 1, 0)
  | 68 => (1, 1, 0, 0, 0, 2)
  | 69 => (1, 1, 0, 0, 1, 2)
  | 70 => (1, 1, 0, 0, 2, 2)
  | 71 => (1, 1, 0, 1, 1, 1)
  | 72 => (1, 1, 0, 1, 1, 2)
  | 73 => (1, 1, 0, 2, 0, 0)
  | 74 => (1, 1, 0, 2, 0, 2)
  | 75 => (1, 1, 1, 0, 2, 1)
  | 76 => (1, 1, 1, 0, 2, 2)
  | 77 => (1, 1, 1, 1, 0, 1)
  | 78 => (1, 1, 1, 1, 1, 1)
  | 79 => (1, 1, 1, 1, 2, 1)
  | 80 => (1, 1, 1, 2, 0, 0)
  | 81 => (1, 1, 1, 2, 0, 1)
  | 82 => (1, 1, 2, 0, 2, 0)
  | 83 => (1, 1, 2, 0, 2, 2)
  | 84 => (1, 1, 2, 1, 1, 0)
  | 85 => (1, 1, 2, 1, 1, 1)
  | 86 => (1, 1, 2, 2, 0, 0)
  | 87 => (1, 1, 2, 2, 2, 0)
  | 88 => (1, 2, 0, 0, 1, 1)
  | 89 => (1, 2, 0, 0, 1, 2)
  | 90 => (1, 2, 0, 1, 0, 1)
  | 91 => (1, 2, 0, 1, 0, 2)
  | 92 => (1, 2, 1, 0, 2, 0)
  | 93 => (1, 2, 1, 2, 0, 0)
  | 94 => (1, 2, 2, 0, 1, 0)
  | 95 => (2, 0, 0, 0, 0, 0)
  | 96 => (2, 0, 0, 0, 0, 1)
  | 97 => (2, 0, 0, 1, 0, 0)
  | 98 => (2, 0, 0, 1, 0, 1)
  | 99 => (2, 0, 0, 1, 2, 0)
  | 100 => (2, 0, 0, 2, 2, 0)
  | 101 => (2, 0, 0, 2, 2, 1)
  | 102 => (2, 0, 1, 0, 1, 0)
  | 103 => (2, 0, 1, 0, 1, 2)
  | 104 => (2, 0, 1, 1, 2, 0)
  | 105 => (2, 0, 1, 1, 2, 2)
  | 106 => (2, 0, 1, 2, 1, 0)
  | 107 => (2, 0, 1, 2, 1, 2)
  | 108 => (2, 0, 2, 0, 0, 1)
  | 109 => (2, 0, 2, 0, 0, 2)
  | 110 => (2, 0, 2, 0, 1, 1)
  | 111 => (2, 1, 0, 0, 2, 1)
  | 112 => (2, 1, 0, 0, 2, 2)
  | 113 => (2, 1, 1, 0, 1, 1)
  | 114 => (2, 1, 1, 1, 1, 0)
  | 115 => (2, 1, 2, 1, 0, 0)
  | 116 => (2, 1, 2, 2, 0, 0)
  | 117 => (2, 2, 0, 0, 1, 1)
  | 118 => (2, 2, 0, 0, 2, 1)
  | 119 => (2, 2, 1, 0, 1, 0)
  | 120 => (2, 2, 1, 1, 0, 0)
  | 121 => (2, 2, 2, 1, 0, 0)
  | 122 => (2, 2, 2, 2, 2, 2)
  | _ => A3B8.baseTuple

private def A3B8.maskAt (idx : ℕ) : ℕ :=
  match idx with
  | 0 => 5316911985925146734880010229021412257
  | 1 => 5316911983139663491615230440144633856
  | 2 => 5651815134228987075063843665158864896
  | 3 => 5316911983139663491615368909890256896
  | 4 => 5981531055349022481397892040018102507
  | 5 => 5316911988401026813777514848269111019
  | 6 => 8016906353294172683817778985468690864
  | 7 => 5316912003256317034098257360264243760
  | 8 => 5316911983139663491619595432587427840
  | 9 => 5316911985615562754844966934087205248
  | 10 => 5316911987163639355026422055022100507
  | 11 => 5651815130824790196854587352985143835
  | 12 => 5316911987166061863572449592875158043
  | 13 => 5981531051635533179338987287768728283
  | 14 => 5316911992114875270691933598389930715
  | 15 => 8016906349967345568119979548988386209
  | 16 => 5316912006970146716532652508058987008
  | 17 => 5316911983454121539994940947720514091
  | 18 => 5449574432603955669624402306257802135
  | 19 => 5491026328382898362476288742499817515
  | 20 => 5654671266469859655057561681568387603
  | 21 => 6770998492447917777642639530674624842
  | 22 => 5981693314625851694761283618028394731
  | 23 => 5317177560892851485610099144330352832
  | 24 => 8059352560656363986554941381396370343
  | 25 => 5319356033304633918157313466442168347
  | 27 => 13620438307375786250880418042
  | 28 => 3298534883328
  | 30 => 13620438307375839852072272122
  | 31 => 70300024700928
  | 33 => 13620438307377475925374402810
  | 34 => 2115391652364288
  | 36 => 13620466641574683468852363514
  | 37 => 28334415073298620612656
  | 39 => 13929918686240263550946773531
  | 40 => 4023980520317921726807673371
  | 42 => 10216089409172005538219928299
  | 43 => 3713848562953787368211054640
  | 45 => 8047178781861396343779954866148049
  | 46 => 8050968114432704249632010331640347
  | 48 => 243398821181990574681914274224128
  | 49 => 10636979052716546963738091906551835
  | 51 => 42446220981722911138241335090451181
  | 52 => 1236078487598364264646467903394347
  | 54 => 4333474974656072190431070763
  | 55 => 4333474974655993987666545195
  | 56 => 4333474974658526300384266795
  | 57 => 105484396789760
  | 58 => 2748779069440
  | 59 => 3241291559206912
  | 63 => 4333494159269908844338219563
  | 64 => 4642945883053883951350284315
  | 65 => 929125613356913421772685360
  | 66 => 19184658978143167578496
  | 67 => 4023980585777677233293361179
  | 68 => 3713848459908050194254037040
  | 72 => 124873928042655902608836194188924940
  | 73 => 172401100605873441499126310113792
  | 74 => 2856136573143165470663650124159032
  | 75 => 124919361061601414795479594148303783
  | 76 => 20992297967358442191869141562956311
  | 77 => 306137930087186603268145693626923
  | 81 => 10524913004772434252998380241
  | 82 => 4333474974655993025593870891
  | 84 => 13620438307375787075514138874
  | 85 => 8053063680
  | 90 => 10834534867461743527711473904
  | 91 => 928483363879108504794955824
  | 93 => 10274117811618330765622913771
  | 94 => 3713848452271214123317985328
  | 99 => 258614961859700416584885248987883
  | 100 => 262523445069124616987009888704560
  | 102 => 304246359596103290230311495930605
  | 103 => 308514774962614530154940162118187
  | 108 => 1548081848428969174866334619
  | 109 => 4023952187001664408700064267
  | 110 => 334903151399446207915215359125787171
  | 111 => 4023961926963736112017707675
  | 112 => 664619072209358989782663798896728299
  | 113 => 4952440179935257343887448256
  | 114 => 2699994370464641261330058550606795675
  | 115 => 19807730400255999581540825115
  | 116 => 310132069203932591776436779
  | 117 => 2475880373763807214384972160
  | 118 => 2199090364416
  | 119 => 334903147535081678735568534314188858
  | 120 => 140673063845888
  | 121 => 664619072209358989782663800029186283
  | 122 => 8825234046295295946235871482
  | 123 => 2699994366455186471871954767762923904
  | 124 => 23574733560384150686289463851
  | 125 => 164423684003925015232454666
  | 135 => 10215541328233870278092919521
  | 136 => 4023952187001663309188436523
  | 138 => 9905938170529594547258791936
  | 139 => 70300024707072
  | 141 => 13619768028133131076378015984
  | 142 => 310132069201680791962227243
  | 144 => 13620438307375786250981081338
  | 145 => 3713827201405865129165193216
  | 147 => 9904729240102797501431545856
  | 148 => 70306467151872
  | 150 => 9921135066880679384777466058
  | 151 => 3728336995379723517850525744
  | 162 => 928578109734449966846318640
  | 163 => 618974834242895574674182656
  | 164 => 4332794952155610816159715883
  | 165 => 4023961926963700927645619099
  | 166 => 2748779074048
  | 167 => 310132069202806691869528619
  | 171 => 4333474974656072186404538923
  | 172 => 618970609938502695245578240
  | 173 => 779233069837393019601979921
  | 174 => 3716398825365003799250338224
  | 175 => 2748854566912
  | 176 => 3873398331002469467075149882
  | 189 => 14239413141618679557795091179
  | 190 => 928578109734370802009266224
  | 192 => 10215541328233871102726640365
  | 193 => 310132069199565680019509803
  | 198 => 10524913004772434253102189265
  | 199 => 4333474974655993019554073131
  | 201 => 13620438307375787075602219258
  | _ => 0

private def A3B8.qIdx (q : (Fin 2 × Fin 2 × Fin 2) × (Fin 3 × Fin 3 × Fin 3)) : ℕ :=
  (q.1.1.val * 4 + q.1.2.1.val * 2 + q.1.2.2.val) * 27 +
    (q.2.1.val * 9 + q.2.2.1.val * 3 + q.2.2.2.val)

private def A3B8.tupleXor (t : A3B8.Tuple) : ℕ :=
  let a0 := t.1.val; let a1 := t.2.1.val
  let b0 := t.2.2.1.val; let b1 := t.2.2.2.1.val
  let c0 := t.2.2.2.2.1.val; let c1 := t.2.2.2.2.2.val
  A3B8.maskAt (0 * 27 + (a0 * 9 + b0 * 3 + c0)) ^^^
  A3B8.maskAt (1 * 27 + (a0 * 9 + b0 * 3 + c1)) ^^^
  A3B8.maskAt (2 * 27 + (a0 * 9 + b1 * 3 + c0)) ^^^
  A3B8.maskAt (3 * 27 + (a0 * 9 + b1 * 3 + c1)) ^^^
  A3B8.maskAt (4 * 27 + (a1 * 9 + b0 * 3 + c0)) ^^^
  A3B8.maskAt (5 * 27 + (a1 * 9 + b0 * 3 + c1)) ^^^
  A3B8.maskAt (6 * 27 + (a1 * 9 + b1 * 3 + c0)) ^^^
  A3B8.maskAt (7 * 27 + (a1 * 9 + b1 * 3 + c1))

private lemma A3B8.base_tight : A3B8.valZ A3B8.baseTuple = 2 := by decide
private lemma A3B8.nonTight_val : A3B8.valZ A3B8.nonTightTuple = 8 := by decide
private lemma A3B8.chosen_tight : ∀ i : Fin 123, A3B8.valZ (A3B8.chosenTuple i) = 2 := by decide
private lemma A3B8.rowXor_eq :
    ∀ i : Fin 123, A3B8.tupleXor (A3B8.chosenTuple i) ^^^ A3B8.tupleXor A3B8.baseTuple = 1 <<< i.val := by
  decide +kernel

private def A3B8.dualZ (k : Fin 123) (q : (Fin 2 × Fin 2 × Fin 2) × (Fin 3 × Fin 3 × Fin 3)) : ℤ :=
  if (A3B8.maskAt (A3B8.qIdx q)).testBit k.val then 1 else 0

private def A3B8.dualLin : SymmetricMerminBehaviour 3 →ₗ[ℝ] (Fin 123 → ℝ) where
  toFun p k := ∑ q, p q * (A3B8.dualZ k q : ℝ)
  map_add' p q := by funext k; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    congr 1; funext q; ring

private def A3B8.vertexDualZ (t : A3B8.Tuple) (k : Fin 123) : ℤ :=
  let a0 := t.1.val; let a1 := t.2.1.val
  let b0 := t.2.2.1.val; let b1 := t.2.2.2.1.val
  let c0 := t.2.2.2.2.1.val; let c1 := t.2.2.2.2.2.val
  (if (A3B8.maskAt (0 * 27 + (a0 * 9 + b0 * 3 + c0))).testBit k.val then (1 : ℤ) else 0) +
  (if (A3B8.maskAt (1 * 27 + (a0 * 9 + b0 * 3 + c1))).testBit k.val then 1 else 0) +
  (if (A3B8.maskAt (2 * 27 + (a0 * 9 + b1 * 3 + c0))).testBit k.val then 1 else 0) +
  (if (A3B8.maskAt (3 * 27 + (a0 * 9 + b1 * 3 + c1))).testBit k.val then 1 else 0) +
  (if (A3B8.maskAt (4 * 27 + (a1 * 9 + b0 * 3 + c0))).testBit k.val then 1 else 0) +
  (if (A3B8.maskAt (5 * 27 + (a1 * 9 + b0 * 3 + c1))).testBit k.val then 1 else 0) +
  (if (A3B8.maskAt (6 * 27 + (a1 * 9 + b1 * 3 + c0))).testBit k.val then 1 else 0) +
  (if (A3B8.maskAt (7 * 27 + (a1 * 9 + b1 * 3 + c1))).testBit k.val then 1 else 0)

private lemma A3B8.dualLin_vertex (t : A3B8.Tuple) (k : Fin 123) :
    A3B8.dualLin (symmetricMerminVertex 3 (A3B8.mkStrat t)) k = (A3B8.vertexDualZ t k : ℝ) := by
  simp only [A3B8.dualLin, LinearMap.coe_mk, AddHom.coe_mk, symmetricMerminVertex]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ (xyz : Fin 2 × Fin 2 × Fin 2),
      ∑ p : Fin 3 × Fin 3 × Fin 3,
        (if (A3B8.mkStrat t).1 xyz.1 = p.1 ∧ (A3B8.mkStrat t).2.1 xyz.2.1 = p.2.1 ∧
            (A3B8.mkStrat t).2.2 xyz.2.2 = p.2.2 then (1 : ℝ) else 0) *
          (A3B8.dualZ k (xyz, p) : ℝ) =
      (A3B8.dualZ k (xyz, ((A3B8.mkStrat t).1 xyz.1, (A3B8.mkStrat t).2.1 xyz.2.1, (A3B8.mkStrat t).2.2 xyz.2.2)) : ℝ) := by
    intro xyz
    rw [Finset.sum_eq_single ((A3B8.mkStrat t).1 xyz.1, (A3B8.mkStrat t).2.1 xyz.2.1, (A3B8.mkStrat t).2.2 xyz.2.2)]
    · simp
    · intro p _ hp
      have hne : ¬ ((A3B8.mkStrat t).1 xyz.1 = p.1 ∧ (A3B8.mkStrat t).2.1 xyz.2.1 = p.2.1 ∧
          (A3B8.mkStrat t).2.2 xyz.2.2 = p.2.2) := by
        rintro ⟨h1, h2, h3⟩
        apply hp
        ext <;> simp [h1, h2, h3]
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, A3B8.dualZ, A3B8.qIdx, A3B8.mkStrat, A3B8.vertexDualZ,
    Fin.val_zero, Fin.val_one]
  norm_num
  ring

private lemma A3B8.zmod2_add_ite (b1 b2 : Bool) :
    (if b1 = true then (1 : ZMod 2) else 0) + (if b2 = true then (1 : ZMod 2) else 0) =
      if (xor b1 b2) = true then 1 else 0 := by
  cases b1 <;> cases b2 <;> decide

private lemma A3B8.zmod2_sub_ite (b1 b2 : Bool) :
    (if b1 = true then (1 : ZMod 2) else 0) - (if b2 = true then (1 : ZMod 2) else 0) =
      if (xor b1 b2) = true then 1 else 0 := by
  cases b1 <;> cases b2 <;> decide

private lemma A3B8.cast_ite_zmod2 (b : Bool) :
    (((if b = true then (1 : ℤ) else 0) : ℤ) : ZMod 2) = if b = true then 1 else 0 := by
  cases b <;> simp

private lemma A3B8.vertexDualZ_zmod2 (t : A3B8.Tuple) (k : Fin 123) :
    (A3B8.vertexDualZ t k : ZMod 2) =
      if (A3B8.tupleXor t).testBit k.val = true then 1 else 0 := by
  unfold A3B8.vertexDualZ A3B8.tupleXor
  simp only [Int.cast_add, Nat.testBit_xor, apply_ite (Int.cast : ℤ → ZMod 2), Int.cast_one, Int.cast_zero]
  repeat rw [A3B8.zmod2_add_ite]

private lemma A3B8.finrank_face_ge :
    123 ≤ Module.finrank ℝ
      (vectorSpan ℝ {p ∈ symmetricMerminLocalPolytope 3 | symmetricMerminValue 3 p = 2}) := by
  let F := {p ∈ symmetricMerminLocalPolytope 3 | symmetricMerminValue 3 p = 2}
  have hbase_mem : symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple) ∈ F := by
    refine ⟨subset_convexHull ℝ _ ⟨_, rfl⟩, ?_⟩
    rw [A3B8.val_vertex]
    have ht : A3B8.toTuple (A3B8.mkStrat A3B8.baseTuple) = A3B8.baseTuple := by decide
    rw [ht, A3B8.base_tight]; norm_num
  have hchosen_mem : ∀ i : Fin 123, symmetricMerminVertex 3 (A3B8.mkStrat (A3B8.chosenTuple i)) ∈ F := by
    intro i
    refine ⟨subset_convexHull ℝ _ ⟨_, rfl⟩, ?_⟩
    rw [A3B8.val_vertex]
    have ht : A3B8.toTuple (A3B8.mkStrat (A3B8.chosenTuple i)) = A3B8.chosenTuple i := by
      rcases A3B8.chosenTuple i with ⟨a0, a1, b0, b1, c0, c1⟩; rfl
    rw [ht, A3B8.chosen_tight i]; norm_num
  let vecs : Fin 123 → vectorSpan ℝ F := fun i =>
    ⟨symmetricMerminVertex 3 (A3B8.mkStrat (A3B8.chosenTuple i)) -
      symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple),
     vsub_mem_vectorSpan ℝ (hchosen_mem i) hbase_mem⟩
  let MZ : Matrix (Fin 123) (Fin 123) ℤ := Matrix.of fun i k =>
    A3B8.vertexDualZ (A3B8.chosenTuple i) k - A3B8.vertexDualZ A3B8.baseTuple k
  have hMZ_mod2 : MZ.map (Int.castRingHom (ZMod 2)) = (1 : Matrix (Fin 123) (Fin 123) (ZMod 2)) := by
    ext i k
    change ((A3B8.vertexDualZ (A3B8.chosenTuple i) k - A3B8.vertexDualZ A3B8.baseTuple k : ℤ) : ZMod 2) =
      if i = k then 1 else 0
    rw [Int.cast_sub, A3B8.vertexDualZ_zmod2, A3B8.vertexDualZ_zmod2, A3B8.zmod2_sub_ite]
    have hxor := congrArg (fun n => n.testBit k.val) (A3B8.rowXor_eq i)
    rw [Nat.testBit_xor] at hxor
    have h1 : (1 <<< i.val).testBit k.val = decide (i = k) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik; simp
      · have : i.val ≠ k.val := fun h => hik (Fin.ext h)
        simp [hik, this]
    rw [h1] at hxor
    rw [hxor]
    by_cases hik : i = k <;> simp [hik]
  have hdetZ : MZ.det ≠ 0 := by
    intro h0
    have h1 : (Int.castRingHom (ZMod 2)) MZ.det = 0 := by rw [h0, map_zero]
    have h2 : (Int.castRingHom (ZMod 2)) MZ.det = (MZ.map (Int.castRingHom (ZMod 2))).det :=
      RingHom.map_det (Int.castRingHom (ZMod 2)) MZ
    rw [hMZ_mod2, Matrix.det_one] at h2
    rw [h2] at h1
    exact one_ne_zero h1
  let MR : Matrix (Fin 123) (Fin 123) ℝ := MZ.map (Int.castRingHom ℝ)
  have hdetR : MR.det ≠ 0 := by
    have h2 : MR.det = (Int.castRingHom ℝ) MZ.det :=
      (RingHom.map_det (Int.castRingHom ℝ) MZ).symm
    rw [h2]
    exact Int.cast_ne_zero.mpr hdetZ
  have hMR_eq : ∀ i k : Fin 123, MR i k = A3B8.dualLin (vecs i).val k := by
    intro i k
    change ((A3B8.vertexDualZ (A3B8.chosenTuple i) k - A3B8.vertexDualZ A3B8.baseTuple k : ℤ) : ℝ) =
      A3B8.dualLin (symmetricMerminVertex 3 (A3B8.mkStrat (A3B8.chosenTuple i)) -
        symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple)) k
    rw [Int.cast_sub, map_sub, Pi.sub_apply, A3B8.dualLin_vertex, A3B8.dualLin_vertex]
  have hli : LinearIndependent ℝ vecs := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : Matrix.vecMul g MR = 0 := by
      ext k
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      have hmap : A3B8.dualLin (∑ i : Fin 123, g i • (vecs i).val) k = 0 := by
        have hsum : (∑ i : Fin 123, g i • (vecs i).val) = 0 := by
          have := congrArg Subtype.val hg
          simpa [Submodule.coe_sum, Submodule.coe_smul] using this
        rw [hsum, map_zero, Pi.zero_apply]
      rw [map_sum] at hmap
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at hmap
      simpa [hMR_eq] using hmap
    have hunit : IsUnit MR.det := isUnit_iff_ne_zero.mpr hdetR
    have hinv : Matrix.vecMul (Matrix.vecMul g MR) MR⁻¹ = g := by
      rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv MR hunit, Matrix.vecMul_one]
    rw [h0, Matrix.zero_vecMul] at hinv
    intro i
    exact congrFun hinv.symm i
  have hcard := hli.fintype_card_le_finrank
  simpa using hcard

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨A3B8.val_ge_two, ?_, ?_, ?_⟩
  · refine ⟨symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple),
      subset_convexHull ℝ _ ⟨_, rfl⟩, ?_⟩
    rw [A3B8.val_vertex]
    have ht : A3B8.toTuple (A3B8.mkStrat A3B8.baseTuple) = A3B8.baseTuple := by decide
    rw [ht, A3B8.base_tight]; norm_num
  · refine ⟨symmetricMerminVertex 3 (A3B8.mkStrat A3B8.nonTightTuple),
      subset_convexHull ℝ _ ⟨_, rfl⟩, ?_⟩
    rw [A3B8.val_vertex]
    have ht : A3B8.toTuple (A3B8.mkStrat A3B8.nonTightTuple) = A3B8.nonTightTuple := by decide
    rw [ht, A3B8.nonTight_val]; norm_num
  · let P := symmetricMerminLocalPolytope 3
    let F := {p ∈ P | symmetricMerminValue 3 p = 2}
    have hle1 : Module.finrank ℝ (vectorSpan ℝ F) + 1 ≤ Module.finrank ℝ (vectorSpan ℝ P) := by
      let f : vectorSpan ℝ P →ₗ[ℝ] ℝ := A3B8.valLin.domRestrict (vectorSpan ℝ P)
      have hsurj : LinearMap.range f = ⊤ := by
        rw [eq_top_iff]
        intro r _
        have hv1 : symmetricMerminVertex 3 (A3B8.mkStrat A3B8.nonTightTuple) ∈ P :=
          subset_convexHull ℝ _ ⟨_, rfl⟩
        have hv0 : symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple) ∈ P :=
          subset_convexHull ℝ _ ⟨_, rfl⟩
        let d : vectorSpan ℝ P :=
          ⟨symmetricMerminVertex 3 (A3B8.mkStrat A3B8.nonTightTuple) -
            symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple),
           vsub_mem_vectorSpan ℝ hv1 hv0⟩
        have hfd : f d = 6 := by
          change A3B8.valLin
            (symmetricMerminVertex 3 (A3B8.mkStrat A3B8.nonTightTuple) -
              symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple)) = 6
          rw [map_sub]
          change symmetricMerminValue 3 (symmetricMerminVertex 3 (A3B8.mkStrat A3B8.nonTightTuple)) -
            symmetricMerminValue 3 (symmetricMerminVertex 3 (A3B8.mkStrat A3B8.baseTuple)) = 6
          rw [A3B8.val_vertex, A3B8.val_vertex]
          have ht1 : A3B8.toTuple (A3B8.mkStrat A3B8.nonTightTuple) = A3B8.nonTightTuple := by decide
          have ht0 : A3B8.toTuple (A3B8.mkStrat A3B8.baseTuple) = A3B8.baseTuple := by decide
          rw [ht1, ht0, A3B8.nonTight_val, A3B8.base_tight]; norm_num
        refine ⟨(r / 6) • d, ?_⟩
        rw [map_smul, hfd, smul_eq_mul]
        ring
      have hrn := LinearMap.finrank_range_add_finrank_ker f
      rw [hsurj, finrank_top, Module.finrank_self] at hrn
      have hsub : vectorSpan ℝ F ≤ (LinearMap.ker f).map (Submodule.subtype (vectorSpan ℝ P)) := by
        rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨p1, hp1, p2, hp2, rfl⟩
        refine ⟨⟨p1 -ᵥ p2, vsub_mem_vectorSpan ℝ hp1.1 hp2.1⟩, ?_, rfl⟩
        show A3B8.valLin (p1 - p2) = 0
        rw [map_sub]
        change symmetricMerminValue 3 p1 - symmetricMerminValue 3 p2 = 0
        rw [hp1.2, hp2.2, sub_self]
      have hker_eq : Module.finrank ℝ ((LinearMap.ker f).map (Submodule.subtype (vectorSpan ℝ P))) =
          Module.finrank ℝ (LinearMap.ker f) :=
        Submodule.finrank_map_subtype_eq (vectorSpan ℝ P) (LinearMap.ker f)
      have hmono := Submodule.finrank_mono hsub
      rw [hker_eq] at hmono
      omega
    have hP_le : Module.finrank ℝ (vectorSpan ℝ P) ≤ 124 := A3B8.finrank_polytope_le
    have hF_ge : 123 ≤ Module.finrank ℝ (vectorSpan ℝ F) := A3B8.finrank_face_ge
    dsimp only [P, F] at hle1 hP_le hF_ge
    omega
