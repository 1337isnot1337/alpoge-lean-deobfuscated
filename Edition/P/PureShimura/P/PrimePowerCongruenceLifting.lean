/- Reading edition
Uses nilpotency of root elements and a prime-power binomial identity for p ≥ 6 to lift
congruences modulo powers of p, giving a bounded descent result for subgroups containing
the torus.
-/

import P.PureShimura.C.CanonicalUnipotentCosetRepresentatives
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

theorem pow_prime_nilpotent_perturb {B : Type} [Ring B] [Algebra R B] {p : ℕ} (hp : p.Prime) (hSixLeP : 6 ≤ p) {ε : R} (e1 : ε * ε = 0) (e2 : p * ε = 0) {N : B}
    (h : N ^ 3 = 0) (Y : B) : (N + ε • Y + 1) ^ p = (N + 1) ^ p := by
  have k : ∀ m : ℕ, ∃ W, (N + ε • Y) ^ m = N ^ m + ε • W := fun m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨W, e⟩ := ih
      exact ⟨N ^ m * Y + W * (N + ε • Y), by rw [pow_succ, e, add_mul, mul_add, mul_smul_comm, smul_mul_assoc, ← pow_succ, add_assoc, ← smul_add]⟩
  rw [(Commute.one_right _).add_pow, (Commute.one_right _).add_pow]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [one_pow, mul_one, mul_one]
  by_cases m0 : m = 0
  · rw [m0, pow_zero, pow_zero]
  by_cases m1 : m < p
  · obtain ⟨W, e⟩ := k m
    obtain ⟨c, f⟩ := hp.dvd_choose_self m0 m1
    rw [e, add_mul, ← nsmul_eq_mul' (ε • W), ← smul_assoc, nsmul_eq_mul, f, Nat.cast_mul (α := R), mul_right_comm, e2, zero_mul, zero_smul,
      add_zero]
  · obtain ⟨W, e⟩ := k 3
    rw [pow_eq_zero_of_le (by omega) h, pow_eq_zero_of_le (show 3 + 3 ≤ m by omega) (by
      rw [pow_add, e, h, zero_add, smul_mul_smul_comm, e1, zero_smul])]
theorem root_elt_pow (γ : TaggedIndex H R) (hi : H.wt i ≠ 0) (a : R) (k : ℕ) : x H i a ^ k = x H i (k * a) := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, rootElt_zero]
  | succ k ih => rw [pow_succ, ih, γ.root_mul_root hi, Nat.cast_succ, add_mul, one_mul]
theorem root_elt_sub_one_cube_eq_zero (γ : TaggedIndex H R) (hi : H.wt i ≠ 0) (a : R) : (x H i a - 1) ^ 3 = 0 := by
  rw [show x H i a - 1 = ad H.L R (Pi.single i 1) * (a • 1 + (Ring.inverse 2 * a ^ 2) • ad H.L R (Pi.single i 1)) by
    rw [x, mul_add, mul_smul_comm, mul_smul_comm, mul_one, ← pow_two, add_assoc, add_sub_cancel_left],
    (((Commute.one_right _).smul_right a).add_right ((Commute.refl _).smul_right _)).mul_pow, γ.ResidueVector i hi, zero_mul]
section
variable {R' : Type} [CommRing R'] (φ : R →+* R') {S : Submonoid (SquareMatrix n R)}
theorem map_mem_torus (h : g ∈ T H A) : φ.mapMatrix g ∈ T H ⊤ :=
  add_bound_le_pow (M := (T H ⊤).comap φ.mapMatrix) (fun ν u _ _ => show φ.mapMatrix _ ∈ _ from mapMatrix_tensorPow (H := H) φ ν u ▸ torusElt_mem_torus2 ν _) h
theorem AdmissibleRing.upper_mem_of_reduction_trivial (γ : AdmissibleRing H R) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S) (h : g ∈ Upper H Λ ⊤ ν) (e : φ.mapMatrix g = 1) :
    g ∈ S := by
  obtain ⟨s, nd, -, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ ν 0)
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.toTaggedIndex.change_support_weight_bound (lattice_add_mem2 Λ) nd hs ((mem_upper_iff_homogeneous γ.toTaggedIndex).1 h)
  rw [mapMatrix_unipotentProduct2 _ γ.two] at e
  have := ((γ.map φ).toTaggedIndex.change_support_weight_bound (lattice_add_mem2 Λ) nd hs (one_mem _)).unique ⟨fun i p => by rw [a1 i p, map_zero], e.symm⟩ ⟨fun _ _ => rfl, (unipotentProduct_zero s).symm⟩
  exact ordered_product_mem fun i p => k i _ (ne_zero_of_mem_level ((hs i).1 p)) ((hs i).1 p).1 (congrFun this i)
theorem AdmissibleRing.mem_of_mapMatrix_eq_one [IsLocalRing R] [Nontrivial R'] (γ : AdmissibleRing H R) (hundred_le_lam : leviDecompProperty H R Λ) (k : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → φ a = 0 → x H i a ∈ S)
    (t : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ S) (h : g ∈ G H Λ ⊤) (e : φ.mapMatrix g = 1) : g ∈ S := by
  have γ' := γ.map φ
  obtain ⟨g', -, f⟩ := G_le_units γ.toTaggedIndex h
  obtain ⟨u, a1, u', a2, m, a3, rfl⟩ := hundred_le_lam 1 g h (isUnit_lead f fun a b c z => (z.map φ).ne_zero
    ((partitionEntropy e a b).trans (one_apply_ne fun y => by simp [y] at c)))
  have hMappedCondition := mem_torus_of_mem_centralizer_group (ones_coweight_regular γ.standard_statement) a3
  have hMapUMemUpperNeg : φ.mapMatrix u ∈ Upper H Λ ⊤ (-1) := map_mem_unipotent φ γ.two a1
  have hMapUPrimeMemUpperPos : φ.mapMatrix u' ∈ Upper H Λ ⊤ 1 := map_mem_unipotent φ γ.two a2
  obtain ⟨v, v1, v2⟩ := exists_inv_mem γ'.toTaggedIndex hMapUMemUpperNeg
  rw [map_mul, map_mul, mul_assoc] at e
  have e1 : v * 1 = φ.mapMatrix m * φ.mapMatrix u' := by rw [← e, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul]
  have e2 := γ'.target_matches limMatrix_const_one (by rw [one_mul, mul_one, weightProj_idem]) (T_le_G (map_mem_torus φ hMappedCondition)) (torus_weight_preserving (map_mem_torus φ hMappedCondition)) v1 hMapUPrimeMemUpperPos e1
  rw [← e2, mul_one, one_mul] at e1
  have hFactorEqOne := upper_inter_opposite_eq_one γ'.toTaggedIndex hMapUPrimeMemUpperPos (e1 ▸ v1)
  rw [← e2, hFactorEqOne, mul_one, mul_one] at e
  exact mul_mem (mul_mem (γ.upper_mem_of_reduction_trivial φ k a1 e) (t m hMappedCondition e2.symm)) (γ.upper_mem_of_reduction_trivial φ k a2 hFactorEqOne)
end
theorem congrMod_iff_quotient_map_eq {I : Ideal R} : EntrywiseCongrMod I g g' ↔ (Ideal.Quotient.mk I).mapMatrix g = (Ideal.Quotient.mk I).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (partitionEntropy h a b)⟩
theorem pow_prime_of_congr_root_elt (γ : AdmissibleRing H R) {R' : Type} [CommRing R'] (ψ : R →+* R') {p : ℕ} (hp : p.Prime) (hSixLeP : 6 ≤ p) {ε a : R} (e1 : ψ ε * ψ ε = 0)
    (e2 : p * ψ ε = 0) (hi : H.wt i ≠ 0) (h : EntrywiseCongrMod (Ideal.span {ε}) (x H i a) g) : ψ.mapMatrix (g ^ p) = ψ.mapMatrix (x H i (p * a)) := by
  choose Y hY using fun a b => Ideal.mem_span_singleton.1 (h a b)
  have e : ψ.mapMatrix g = x H i (ψ a) - 1 + ψ ε • ψ.mapMatrix (-of Y) + 1 := by
    rw [add_right_comm, sub_add_cancel, ← mapMatrix_root ψ γ.two]
    ext b c
    show ψ (g b c) = ψ (x H i a b c) + ψ ε * ψ (-Y b c)
    rw [← map_mul, ← map_add, mul_neg, ← hY, Matrix.sub_apply]
    congr 1; ring
  rw [map_pow, e, pow_prime_nilpotent_perturb hp hSixLeP e1 e2 (root_elt_sub_one_cube_eq_zero (γ.map ψ).toTaggedIndex hi _), sub_add_cancel, ← mapMatrix_root ψ γ.two, ← map_pow, root_elt_pow γ.toTaggedIndex hi]
theorem AdmissibleRing.height_condition_of_subgroup_vanishing [IsLocalRing R] (γ : AdmissibleRing H R) (hundred_le_lam : leviDecompProperty H R Λ) {p : ℕ} (hp : p.Prime) (hSixLeP : 6 ≤ p) (nu : ¬IsUnit (p : R))
    {S : Submonoid (SquareMatrix n R)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (j : ℕ)
    (h : ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, EntrywiseCongrMod (Ideal.span {(p : R) ^ (j + 1)}) g s) (hg : g ∈ G H Λ ⊤) :
    ∃ s ∈ S, EntrywiseCongrMod (Ideal.span {(p : R) ^ (j + 1 + 1)}) g s := by
  obtain ⟨s, s1, s2⟩ := h g hg
  obtain ⟨s', hSWitness, hSRelation⟩ := G_le_units γ.toTaggedIndex (h1 s1)
  haveI : Nontrivial (R ⧸ Ideal.span {(p : R) ^ (j + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun z =>
    nu ((isUnit_pow_iff j.succ_ne_zero).1 (Ideal.span_singleton_eq_top.1 z))
  obtain ⟨ψ, hψ⟩ : ∃ ψ, ψ = Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1 + 1)}) := ⟨_, rfl⟩
  have z : (p : R ⧸ _) * ψ ((p : R) ^ (j + 1)) = 0 := by
    rw [← map_natCast ψ, ← map_mul, ← pow_succ', hψ, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  suffices key : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → Ideal.Quotient.mk (Ideal.span {(p : R) ^ (j + 1)}) a = 0 →
      x H i a ∈ (S.map ψ.mapMatrix).comap ψ.mapMatrix by
    obtain ⟨r, r1, r2⟩ := γ.mem_of_mapMatrix_eq_one _ hundred_le_lam key (fun t a _ => ⟨t, h2 a, rfl⟩) (mul_mem hSWitness hg) (by
      rw [map_mul, congrMod_iff_quotient_map_eq.1 s2, ← map_mul, mul_eq_one_comm.1 hSRelation, map_one])
    exact ⟨_, mul_mem s1 r1, congrMod_iff_quotient_map_eq.2 (by rw [← hψ, map_mul, r2, ← map_mul, ← mul_assoc, hSRelation, one_mul])⟩
  intro i a p1 p2 hQuotientEqZero
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hQuotientEqZero)
  obtain ⟨r, r1, r2⟩ := h _ (rootElt_mem_G (a := p ^ j * b) p1 p2 trivial)
  refine ⟨r ^ p, pow_mem r1 p, (pow_prime_of_congr_root_elt γ ψ hp hSixLeP ?_ z p1 r2).trans (congrArg (fun a => ψ.mapMatrix (x H i a)) (by ring))⟩
  have : ψ ((p : R) ^ (j + 1)) = ψ ((p : R) ^ j) * p := by rw [← map_natCast ψ p, ← map_mul]; exact congrArg ψ (pow_succ _ _)
  exact (congrArg (· * _) this).trans ((mul_assoc _ _ _).trans (mul_eq_zero_of_right _ z))

theorem bounded_descent_of_common_extension (hundred_le_lam : boundedCommonFieldExtension) : LocalStructureStatement := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_threshold_local hundred_le_lam σ
  refine ⟨c + 5, by omega, fun Λ p hp k S h1 h2 h g hg j => ?_⟩
  obtain ⟨γ, b⟩ := hc c le_rfl ℤ_[p] (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    (hp.out.coprime_iff_not_dvd.2 fun z => by have := hp.out.dvd_factorial.1 z; omega)))
  have : ∀ j, ∀ g ∈ G H Λ ⊤, ∃ s ∈ S, EntrywiseCongrMod (Ideal.span {(p : ℤ_[p]) ^ (j + 1)}) g s := fun j => by
    induction j with
    | zero => simpa using h
    | succ j ih => exact fun g hg => γ.height_condition_of_subgroup_vanishing (b Λ) hp.out (by omega) PadicInt.prime_p.not_unit h1 h2 j ih hg
  obtain ⟨s, a, e⟩ := this j g hg
  exact ⟨s, a, fun r t => Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ j.le_succ) (e r t)⟩

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
