/- Reading edition
Combines local unit and evaluation identities with uniform height bounds for finite sets
of rational functions on pointed families with finite moduli.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Module NumberField Height WeightedCopyFamily NodalFamily2

namespace CellDecomposition
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul_unit2 {z : X} (h : IsUnitAt2 z f) (h' : IsUnitAt2 z g) : IsUnitAt2 z (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem pow5 {z : X} (h : IsUnitAt2 z f) (n : ℕ) : IsUnitAt2 z (f ^ n) :=
  ⟨pow_ne_zero n h.1, pow_mem h.2.1 n, by rw [← inv_pow]; exact pow_mem h.2.2 n⟩

theorem has_value_at_mul (h : HasValueAt p f a) (h' : HasValueAt p g b) : HasValueAt p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem has_value_at_pow (h : HasValueAt p f a) (n : ℕ) : HasValueAt p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem exists_value_of_mem_localRing (h : f ∈ localRing2 (pointImage p)) : ∃ a, HasValueAt p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem exists_nonzero_value_of_isUnitAt (hV : PointEvaluationProperties) (h : IsUnitAt2 (pointImage p) f) : ∃ a ≠ 0, HasValueAt p f a := by
  obtain ⟨φ, h1, h2⟩ := (hV X L p).1
  exact ⟨_, (h2 ⟨f, h.2.1⟩).2 h, (h1 _ _).2 ⟨_, rfl⟩⟩

theorem small (hP : CurveReductionHeightExists) (Φ : PointedFamily2) (n N : ℕ) (S : Set Φ.K) (hS : S.Finite) (h : Φ.FiniteModuli2 n) :
    ∃ c : ℕ, ForAllMarkedPoints Φ n N fun {E} _ _ φ x H => ∀ f ∈ S, ∀ α, HasValueAt (x.1 ≫ φ.i) f α →
      logHeight₁ α ≤ c * (H + finrank ℚ E) := by
  choose c hc using fun f => hP Φ n N f h
  refine ⟨hS.toFinset.sup c, fun E _ _ φ x y H h1 h2 h3 h4 h5 f hf α hα =>
    (hc f E φ x y H h1 h2 h3 h4 h5 α hα).trans ?_⟩
  have : c f ≤ hS.toFinset.sup c := Finset.le_sup (hS.mem_toFinset.2 hf)
  gcongr

theorem mono14 {K : Type} [Field K] [Algebra K L] {S S' : Set L} (h : S ⊆ S') {m : ℕ} {s : L} {z : L × L × K} :
    IsExtendedAdmissibleScale S m s z → IsExtendedAdmissibleScale S' m s z :=
  Or.imp (fun t => ⟨h t.1, h t.2.1, h t.2.2⟩) fun t => ⟨h t.1, h t.2.1, h t.2.2⟩

end CellDecomposition
open CellDecomposition

theorem assemble_uniform_point_height_bounds : ComparisonDataFromPointHeight := by
  classical
  intro hK hP hE hA hC Φ ν ν' s r k n N₀ ha hm hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.regularCover2 Φ.X ν ν' Φ.chartRatio s r k cl hs
  obtain ⟨m₁, hm₁, μ, y, W, V, η, hW, hη⟩ := hA Φ.toNodalFamily2 Φ.chartRatio Φ.f O cl cf ha hO
  obtain ⟨μ', U, P, hU, hcell⟩ := hC Φ
  let pull : ∀ j, (P j).A → Φ.K := fun j a => Φ.X.presheaf.germ (Φ.π ⁻¹ᵁ (P j).V) _ ((P j).le (P j).mem)
    (Φ.π.appLE (P j).V _ le_rfl a)
  obtain ⟨c, hc⟩ := small hP Φ n N₀ (Set.range (fun i => Φ.f (y i)) ∪ ⋃ j, pull j '' (P j).g)
    ((Set.finite_range _).union (Set.finite_iUnion fun j => (P j).finite.image _)) hm
  refine ⟨(μ + 1) * c, fun m₀ => ?_⟩
  obtain ⟨m, hmm⟩ : ∃ m, m = m₁ * (m₀ + 1) := ⟨_, rfl⟩
  have hm0 : m₀ < m := by nlinarith
  choose S hS hS' using fun j => (hcell j).2 m (by omega)
  have hunit : ∀ i, ∀ z ∈ W i, IsUnitAt2 z (η i ^ (m₀ + 1) / Φ.chartRatio z ^ m) := fun i z hz => by
    rw [hmm, pow_mul, ← div_pow]
    exact pow5 ((hη i).2.2.2.1 z hz).1 _
  have hMem : ∀ i z, Φ.π z ∈ V i → η i ^ (m₀ + 1) * Φ.f (y i) / (Φ.chartRatio z ^ m * Φ.f z) ∈ localRing2 z := fun i z hz => by
    rw [hmm, pow_mul, mul_div_mul_comm, ← div_pow, pow_succ, mul_assoc]
    exact mul_mem (pow_mem ((hη i).2.2.2.2 z hz).1 _) ((hη i).2.2.2.2 z hz).2
  obtain ⟨N₁, hN⟩ := hK.uniformFamilyBound Φ.toNodalFamily2 _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * (η i ^ (m₀ + 1)) ^ k))
    (fun i j => S j (η i ^ (m₀ + 1) * Φ.f (y i))) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z ((hη i).1 hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (hMem i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm0, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x y₀ H h1 h2 h3 h4 h5 a b ha hb => ?_⟩
  replace hc := hc E φ x y₀ H h1 h2 h3 h4 h5
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.curvePointPair E φ.C).1]
  have hw : pointImage (x.1 ≫ φ.i) = φ.i x.centre2 := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = pointImage φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.centre2).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  have h0 : 0 ≤ (c : ℝ) * (H + finrank ℚ E) := by positivity
  have hle : (c : ℝ) * (H + finrank ℚ E) ≤ ((μ + 1) * c : ℕ) * (H + finrank ℚ E) := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) μ) h0
    push_cast
    linarith
  obtain ⟨τ, κ, l, hτ, hl, hκ, hKSpec⟩ := hK.pointParameters _ E φ x
  obtain ⟨l₀, hl₀, hl0Spec⟩ := hK.localIndexBound Φ.X ν ν' Φ.chartRatio s r k cl hs E _ a b m ha hb
  choose Z hDataZ hZ' hNextStep3 using fun j => hM j E φ τ κ _ (h0.trans hle) hκ fun g hg γ hγ => by
    have hx : pointImage (x.1 ≫ φ.i) ∈ Φ.π ⁻¹ᵁ (P j).V := by
      rw [hw]
      change Φ.π _ ∈ (P j).V
      rw [hπ]
      exact hγ.1
    refine (hc (pull j g) (Or.inr (Set.mem_iUnion.2 ⟨j, g, hg, rfl⟩)) γ ?_).trans hle
    refine ((hK.placeResidueProperties _ E _).2.1 _ _ _ _ hx).2 ((((hK.residueLift4 _ _ E).1 _).2.2 _ _ _ _ g γ hx).2 ?_)
    rw [ht]
    exact hγ
  have hfw : IsUnitAt2 (pointImage (x.1 ≫ φ.i)) (Φ.f (pointImage (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := exists_nonzero_value_of_isUnitAt (f := (Φ.f (pointImage (x.1 ≫ φ.i)))⁻¹) hK.placeResidueProperties
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // pointImage (x.1 ≫ φ.i) ∈ W i}, ∃ η' A e, e ≠ 0 ∧ HasValueAt (x.1 ≫ φ.i) (Φ.f (y i)) e ∧
      HasValueAt φ.q (η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (pointImage φ.q) ^ m) η' ∧
      HasValueAt (x.1 ≫ φ.i) (η i ^ (m₀ + 1) / Φ.chartRatio (pointImage (x.1 ≫ φ.i)) ^ m) A ∧
      PluriformTangentCondition x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * e * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z,
        η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (φ.i z) ^ m ∈ localRing2 (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have hPiMemV : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.centre2, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (mul_mem (hMem i _ hPiMemV) hu.2.1) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.almostSuperadditive Φ.toNodalFamily2 (φ.i z)).1
      rw [PointedFamily2.chartRatio, div_pow, inv_pow]
      field_simp
    obtain ⟨η', hEta⟩ := exists_value_of_mem_localRing (p := φ.q) (f := η i ^ (m₀ + 1) * Φ.f (y i) / Φ.c (pointImage φ.q) ^ m) (by
      rw [show pointImage φ.q = _ from (hK.functionExtension _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, hAProp, hA⟩ := exists_nonzero_value_of_isUnitAt hK.placeResidueProperties (hunit i _ hi)
    obtain ⟨e, he0, he⟩ := exists_nonzero_value_of_isUnitAt hK.placeResidueProperties (mul_unit2 ((hη i).2.2.2.1 _ hi).2 hfw)
    rw [div_mul_cancel₀ _ hfw.1] at he
    refine ⟨η', A, e, he0, he, hEta, hA, hKSpec _ m _ _ _ hr hEta ?_ (mul_ne_zero (mul_ne_zero hAProp he0) (pow_ne_zero _ hε))⟩
    convert has_value_at_mul (has_value_at_mul hA he) (has_value_at_pow hε' m) using 1
    have := hfw.1
    have := (hK.almostSuperadditive Φ.toNodalFamily2 (pointImage (x.1 ≫ φ.i))).1
    rw [PointedFamily2.chartRatio, div_pow, inv_pow]
    field_simp
  choose η' A e he0 he hEta hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * e i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, Finset.univ.image e, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hDataZ j), fun z hz => ?_, by simpa using he0, ?_,
    fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, hSumLe, hZilber⟩ := hZ' j z hz
    exact ⟨t1, t2, hSumLe.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)), hZilber⟩
  · refine (Finset.sum_le_card_nsmul _ _ (c * (H + finrank ℚ E) : ℝ) fun w hw => ?_).trans ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
      exact hc _ (Or.inl ⟨i, rfl⟩) _ (he i)
    · have : (Finset.univ.image e).card ≤ μ + 1 := Finset.card_image_le.trans
        ((Fintype.card_subtype_le _).trans (by simp))
      rw [nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      gcongr
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨_, Finset.mem_image_of_mem e (Finset.mem_univ ⟨i, hi⟩), j (y i), fun i' => ?_⟩,
      fun β' hβ' hBeta => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := hl0Spec _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      have hCancel : A ⟨i, hi⟩ * e ⟨i, hi⟩ * ε ^ m * l ^ m / e ⟨i, hi⟩ = A ⟨i, hi⟩ * (ε ^ m * l ^ m) := by
        have := he0 ⟨i, hi⟩
        field_simp
      dsimp only
      rw [hCancel, mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' hBeta hq
      obtain ⟨z, hz, hz'⟩ := hNextStep3 j' β' _ _ hβ' hj' (hEta ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, mono14 ?_ hz'⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _

end ArithmeticCore.SmoothCurveData.MainAssembly
