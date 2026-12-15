/- Reading edition
Proves nonvanishing of coordinates and ring-homomorphism equivariance for the logarithmic
Jacobian determinant, then combines evaluation, descent, and frame hypotheses to prove the
remaining ultraproduct foundation property.
-/

module
public import P.Vojta.P.PrimeSelectionArithmeticFoundations

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AbcCriteria.Assumptions2
open NumberField Module StatementData Filter MvPolynomial

private theorem ne_zero_of_log_jacobian_det_ne_zero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : logJacobianDet d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem map_log_jacobian_det2 {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (logJacobianDet d₀ u) = logJacobianDet d (j ∘ u) := by
  unfold logJacobianDet
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem ultraproduct_foundation_of_frames : ArithmeticCompatibilityReduction := by
  intro value points relation constants hConstants frames hDualDerivations gate 𝒮 X B _ ξ hξ ε hε
  have hJNonnegEv : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, hJNonnegEv] with i h1 hIndexJ b
    have hDetOne15 : ∀ β, logJacobianDet X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [hDetOne15, h1, placeNorm]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le hIndexJ
  classical
  have hXiNe : ∀ β k, ξ β k ≠ 0 := fun β k => ne_zero_of_log_jacobian_det_ne_zero (hξ β) k
  obtain ⟨K₀, hGroundField, hGroundFieldAux, j, kappa, T₀, y₀, hY0, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨xiPre, hjPre⟩ : ∃ xiPre : B → Fin X.s → K₀, ∀ β k, j (xiPre β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, hD0, hDZeroSpec⟩ := hDualDerivations K₀ kappa X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    hConstants K₀ X.K j kappa X.κ X.s T₀ D₀ X.D hbasis hκ ⟨hD0, hDZeroSpec⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have hDetOne15 : ∀ β, j (logJacobianDet D₀ (xiPre β)) = logJacobianDet X.D (ξ β) := fun β => by
    rw [map_log_jacobian_det2 j D₀ X.D hres]
    congr 1
    funext k
    exact hjPre β k
  have hPreNe : ∀ β k, xiPre β k ≠ 0 := fun β k h => hXiNe β k (by rw [← hjPre β k, h, map_zero])
  have hEvalNeZero27 : ∀ β, logJacobianDet D₀ (xiPre β) ≠ 0 := fun β h => hξ β (by rw [← hDetOne15 β, h, map_zero])
  let X₀ : DerivationFrame :=
    { K := K₀, κ := kappa, finiteSet := hY0, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := hD0, dual := hDZeroSpec }
  obtain ⟨S, G, hSSub, hSLeG, hTLeG, hgate⟩ := gate X₀ hs B xiPre hPreNe hEvalNeZero27
  choose coeffBound15 hBounded39 using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |coeffBound15 g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.jet_block_map_eq_top y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => xiPre p.1 p.2) ∪
    Finset.univ.image (fun β => logJacobianDet D₀ (xiPre β))
  have hGMem9 : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have hMemG : ∀ β k, xiPre β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have mem_maxIdeal_pow_iff : ∀ β, logJacobianDet D₀ (xiPre β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have hRhoJ : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have hEventuallySHeight : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (hSSub y hy)) ρ hρ
  have hHtBound : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ coeffBound15 g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => hBounded39 g
  have hEventuallyXiNe : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (hXiNe β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', hJNonnegEv, hRhoJ, hEventuallySHeight, hHtBound, hEventuallyXiNe, hrel]
    with i hZNonneg3 hIndexJ hAtIndex hValid20 hHeightBound70 hui hBoundAux15 b
  obtain ⟨z, hz⟩ := hZNonneg3
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', hFrame⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (logJacobianDet X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      placeLogSum (fun β => z.val (logJacobianDet D₀ (xiPre β))) (fun β k => z.val (xiPre β k)) a b' := by
    have e1 : (fun β => z.val (logJacobianDet D₀ (xiPre β))) = fun β => 𝒮.𝔸.val i (X.ι (logJacobianDet X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (mem_maxIdeal_pow_iff β)).2, RingHom.comp_apply, hDetOne15]
    have e2 : (fun β k => z.val (xiPre β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (hMemG β k)).2, RingHom.comp_apply, hjPre]
    rw [e1, e2, hFrame, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using hAtIndex
  have hHtS : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (hGMem9 y (hSLeG hy))).2]
    exact hValid20 y hy
  have hHtG : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |coeffBound15 g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (hGMem9 g hg)).2]
    refine (hHeightBound70 g hg).trans (mul_le_mul_of_nonneg_right ?_ hIndexJ)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |coeffBound15 g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, hHNonneg, hHDegree, hHEstimate, hSpec⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (hGMem9 g hg)).1) hdisc hHtS hHtG a b' hfz
  have hTEq : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (hGMem9 _ (hTLeG k))).2, RingHom.comp_apply, ← hT]
    rfl
  have hEvalZero : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← hTEq]
    exact hSpec
  exact hHNonneg (hBoundAux15 H hHDegree hHEstimate hEvalZero)

end ArithmeticCore.V.AbcCriteria.Assumptions2
