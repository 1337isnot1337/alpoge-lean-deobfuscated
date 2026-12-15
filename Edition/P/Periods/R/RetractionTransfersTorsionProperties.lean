/- Reading edition
Shows an eightfold retraction transfers torsion definability, mask matching and prime-to-p
triviality of the Galois action from one polarized datum to the other.
-/

import P.Periods.G.GeneralPipelineStatements

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm

namespace retractionTransfersProperties

variable {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)}

def maskSubgroup {g k : ℕ} (X : ArithmeticThetaSystem g k Γ) (σ : Γ) : AddSubgroup (V (Fin g) × V (Fin g)) :=
  AddSubgroup.ofSub {q | X.ValuesConjugate σ q.1 q.2}
    (let ⟨a', h⟩ := packed_mask_image_of_span theta_span_embedding g k Γ X σ 0; ⟨(0, a'), h⟩)
    fun x hx y hy => by
      change X.ValuesConjugate σ (x + -y).1 (x + -y).2
      simp only [← sub_eq_add_neg]
      exact packed_mask_subtractive theta_span_embedding (packed_mask_image_of_span theta_span_embedding) (packed_mask_compatible theta_span_embedding) g k Γ X σ _ _ _ _ hx hy

theorem mem_mask_subgroup_iff {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {q : V (Fin g) × V (Fin g)} :
    q ∈ maskSubgroup X σ ↔ X.ValuesConjugate σ q.1 q.2 :=
  Iff.rfl

theorem exists_torsion_order (X : ArithmeticThetaSystem g k Γ) (a : RatCharSpace (Fin g)) :
    ∃ m : ℕ, m ≠ 0 ∧ m • (a : RatCharSpace (Fin g) ⧸ X.lattice) = 0 := by
  obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
  refine ⟨k * m, mul_ne_zero X.ne_zero m₀, ?_⟩
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
  exact X.exponent _ hm

variable {X : ArithmeticThetaSystem g k Γ} {W : ArithmeticThetaSystem G 1 Γ} {ψ : Fin 8 → Hom X W} {χ : Hom W X} {i₀ : Fin 8}

theorem real_map_mem_period (χ : Hom W X) {x : V (Fin G)} (h : x ∈ W.periodLattice3) : χ.real x ∈ X.periodLattice3 := by
  obtain ⟨a, ha, rfl⟩ := (ArithmeticThetaSystem.mem_periodLattice_iff5 (X := W)).1 h
  exact (ArithmeticThetaSystem.mem_periodLattice_iff5 (X := X)).2 ⟨χ.hLattice10 a, χ.lattice a ha, (χ.realTensor a).symm⟩

theorem action_fixes_sum_of_images (σ : Γ) (a : Fin 8 → RatCharSpace (Fin g))
    (h : ∀ i, X.action σ (a i : RatCharSpace (Fin g) ⧸ X.lattice) = a i) :
    W.action σ ((∑ i, (ψ i).hLattice10 (a i) : RatCharSpace (Fin G)) : RatCharSpace (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).hLattice10 (a i) : RatCharSpace (Fin G)) := by
  rw [QuotientAddGroup.mk_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => (ψ i).action σ _ _ (h i)


theorem matches_masks_of_retraction (hs : IsCompatibleDecomposition ψ χ i₀) (σ : Γ) {b b' : V (Fin G)} (h : W.ValuesConjugate σ b b') :
    X.ValuesConjugate σ (χ.real b) (χ.real b') := by
  obtain ⟨d, -, hd⟩ := hs.scalar
  obtain ⟨a, rfl⟩ := hs.real b
  choose a' ha' using fun i => packed_mask_image_of_span theta_span_embedding _ _ _ X σ (a i)
  have un := packed_mask_compatible theta_span_embedding
  have hW : W.ValuesConjugate σ (∑ i, (ψ i).real (a i)) (∑ i, (ψ i).real (a' i)) := by
    have := mem_mask_subgroup_iff.1 (sum_mem fun i _ =>
      mem_mask_subgroup_iff.2 (EffectiveEnlargedHeightTransfer.matchesPackedMasks_map (hs.embedding i) (ha' i)) :
        ∑ i, ((ψ i).real (a i), (ψ i).real (a' i)) ∈ maskSubgroup W σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have hX : X.ValuesConjugate σ (∑ i, d i • a i) (∑ i, d i • a' i) := by
    have := mem_mask_subgroup_iff.1 (sum_mem fun i _ => zsmul_mem (mem_mask_subgroup_iff.2 (ha' i)) (d i) :
        ∑ i, d i • (a i, a' i) ∈ maskSubgroup X σ)
    simpa [Prod.fst_sum, Prod.snd_sum] using this
  have e : ∀ c : Fin 8 → V (Fin g), χ.real (∑ i, (ψ i).real (c i)) = ∑ i, d i • c i := fun c => by
    simp [map_sum, hd]
  have hp := real_map_mem_period χ (((un _ _ _ W σ).1 _ _ _ _ hW (by rw [sub_self]; exact zero_mem _)).1 h)
  rw [map_sub, e] at hp
  rw [e]
  exact ((un _ _ _ X σ).1 _ _ _ _ hX (by rw [sub_self]; exact zero_mem _)).2 hp

theorem torsion_definability_of_retraction (hs : IsCompatibleDecomposition ψ χ i₀) {e : AlgNumbers →+* ℂ} (h : torsionDefinedOverFinite X e) : torsionDefinedOverFinite W e := by
  intro n n₀
  let v : Bool × Fin G → RatCharSpace (Fin G) := fun t =>
    if t.1 then (Pi.single t.2 (n : ℚ)⁻¹, 0) else (0, Pi.single t.2 (n : ℚ)⁻¹)
  choose a ha using fun t => hs.hLattice10 (v t)
  choose m m₀ hm using fun q : (Bool × Fin G) × Fin 8 => exists_torsion_order X (a q.1 q.2)
  obtain ⟨Z, hZ⟩ := h (∏ q, m q) (Finset.prod_ne_zero_iff.2 fun q _ => m₀ q)
  refine ⟨Z, fun σ hσ y hy => ?_⟩
  have fix : ∀ t, W.action σ (v t : RatCharSpace (Fin G) ⧸ W.lattice) = v t := fun t => by
    rw [ha t]
    refine action_fixes_sum_of_images σ _ fun i => hZ σ hσ _ ?_
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (t, i))
    rw [hc, mul_comm, mul_smul, hm, smul_zero]
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨l, hl⟩ := RationalLattice.mem_int_lattice_iff.1
    (W.le ((QuotientAddGroup.eq_zero_iff _).1 (by rw [QuotientAddGroup.mk_nsmul]; exact hy)))
  have n₁ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n₀
  have hc : c = ∑ t, (if t.1 then l.1 t.2 else l.2 t.2) • v t := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have := congrFun (congrArg Prod.fst hl) i
      rw [Prod.smul_fst, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.fst_sum, Pi.single_apply, ← this]
      field_simp
    · have := congrFun (congrArg Prod.snd hl) i
      rw [Prod.smul_snd, Pi.smul_apply, nsmul_eq_mul] at this
      dsimp only at this
      simp [v, Fintype.sum_prod_type, Finset.sum_apply, Prod.snd_sum, Pi.single_apply, ← this]
      field_simp
  rw [hc, QuotientAddGroup.mk_sum, map_sum]
  simp only [QuotientAddGroup.mk_zsmul, map_zsmul, fix]

theorem prime_condition_of_retraction (hs : IsCompatibleDecomposition ψ χ i₀) {σ : Γ} {p : ℕ} (hp : p.Prime) (h : X.FixesPrimeToPTorsion σ p) :
    W.FixesPrimeToPTorsion σ p := by
  intro n y hn hy
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a, rfl⟩ := hs.hLattice10 c
  choose m m₀ hm using fun i => exists_torsion_order X (a i)
  set M := ∏ i, m i
  have hM : ∀ i, M • (a i : RatCharSpace (Fin g) ⧸ X.lattice) = 0 := fun i => by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = m i * c from hc, mul_comm, mul_smul, hm, smul_zero]
  have M₀ : M ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => m₀ i
  have n₀ : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  set u := (p ^ M.factorization p) ^ n.totient
  have hu : u • ((∑ i, (ψ i).hLattice10 (a i) : RatCharSpace (Fin G)) : RatCharSpace (Fin G) ⧸ W.lattice) =
      (∑ i, (ψ i).hLattice10 (a i) : RatCharSpace (Fin G)) :=
    (nsmul_eq_nsmul_iff_modEq.2 ((Nat.ModEq.pow_totient (Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hn))).of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hy))).trans (one_nsmul _)
  have fix : ∀ i, X.action σ ((u • a i : RatCharSpace (Fin g)) : RatCharSpace (Fin g) ⧸ X.lattice) = (u • a i : RatCharSpace (Fin g)) := by
    intro i
    refine h (M / p ^ M.factorization p) _ ((Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_ordCompl hp M₀)) ?_
    obtain ⟨r, hr⟩ : p ^ M.factorization p ∣ u := dvd_pow_self _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero n₀)).ne'
    have hu' : M / p ^ M.factorization p * u = r * M := by
      calc M / p ^ M.factorization p * u = r * (p ^ M.factorization p * (M / p ^ M.factorization p)) := by
            rw [hr]; ring
        _ = r * M := by rw [Nat.ordProj_mul_ordCompl_eq_self]
    rw [QuotientAddGroup.mk_nsmul, ← mul_smul, hu', mul_smul, hM, smul_zero]
  have e : (u • ∑ i, (ψ i).hLattice10 (a i) : RatCharSpace (Fin G)) = ∑ i, (ψ i).hLattice10 (u • a i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul _ _ _).symm
  rw [← hu, ← QuotientAddGroup.mk_nsmul, e, action_fixes_sum_of_images σ _ fix]

end retractionTransfersProperties

theorem retraction_transfers_properties : retractionTransfersProperties := fun _ _ _ _ _ _ _ _ _ hs =>
  ⟨fun _ => retractionTransfersProperties.torsion_definability_of_retraction hs, fun _ =>
    ⟨fun _ _ => retractionTransfersProperties.matches_masks_of_retraction hs _, fun _ hp => retractionTransfersProperties.prime_condition_of_retraction hs hp⟩⟩

end PeriodLatticeRealization.UniformExplicitBoundsForm
