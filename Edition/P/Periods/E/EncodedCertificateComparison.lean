/- Reading edition
Defines compatibility between encoded data and certificates, transfers comparison tests
through an embedding and proves that the canonical subset belongs to the given nonempty
family.
-/

import P.Periods.D.DotProductSeparationAndEncodingUniqueness
import P.Periods.P.PeriodMatricesAndThetaTableCriterion
import P.Periods.S.SubalgebraInertiaCriteria
import P.Periods.P.PartialPeriodSearchAndDecoding
import P.Periods.M.MinorRankSpanCharacterization
import P.Periods.T.ThetaTableRealizationAtDividingLevels

open ArithBounds.IsArithmeticSubgroup
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : Reduction2 f →+* AlgebraicClosureRat} {K : AlgebraicIntermediateField2}

def ConsistencyIndex.IsChartCompatible (φ : Reduction2 f →+* AlgebraicClosureRat) (β : Module.Basis (Fin n) ℚ K) (x : ConsistencyIndex n g k f)
    (c : HasCertificate g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : AbelianVariety5 K, c.MarkedSystemPresentation A →
    QuotientRepresentation (x.2.2.joinAt β) A

private theorem rank_ne_iff_exists_separator (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → Reduction2 f)
    (A : α → β → Reduction2 f) : minorRank2 (fun z : Option α => z.elim w A) ≠ minorRank2 A ↔
      ∃ v : β → AlgebraicClosureRat, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [minor_rank_eq_finrank_mapped_span h, minor_rank_eq_finrank_mapped_span h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span AlgebraicClosureRat (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule AlgebraicClosureRat _ =>
      Module.finrank AlgebraicClosureRat W) (Submodule.span_insert_eq_span m)
  · simp only [mem_span_iff_dotProduct_vanishes, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem correspondence_iff_list_conditions (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → Reduction2 f}
    {v : Fin m → CertificatePoint g k → Reduction2 f} {v' : Fin m' → CertificatePoint g k →
      Reduction2 f} {c : HasCertificate g k m}
    {c' : HasCertificate g k m'} (ho : c.origin = φ ∘ o) (hWitness : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (CertificatePoint g k × CertificatePoint g k)) : MatchesUpToScalar q d o v v' S ↔ c.MatchesUpToScalar c' q d S := by
  refine and_congr (by simp only [congr_iff_exists_smul_shift, zero_add, Finset.mem_coe]) ?_
  simp only [rank_ne_iff_exists_separator h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, hWitness, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem affineCompatible_iff (h : Function.Injective φ) {m : ℕ} {v : Fin m → CertificatePoint g k →
    Reduction2 f}
    {c : HasCertificate g k m} (hWitness : ∀ i, c.value i = φ ∘ v i) {r : Reduction2 f} {γ : RingAut AlgebraicClosureRat}
    (hγ : ∀ x, γ (φ x) = φ (quadratic_packing_normal_form r x)) (l l' : CertificatePoint g k) :
      AffineCompatible r v l l' ↔ c.AffineCompatible γ l l' := by
  simp only [AffineCompatible, HasCertificate.AffineCompatible, hWitness, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem IsChartCover.constraints_iff_split {Z : Finset (Reduction2 f)} (h : IsChartCover Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → Reduction2 f} (hκ : ∀ i, φ (κ i) = β i) {x y : ConsistencyIndex n g k f} {c c'}
      (hx : x.IsChartCompatible φ β c) (hy : y.IsChartCompatible φ β c') :
    IsLinearizable Z κ q d x y ↔ c.ValuationLogChartInputs c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : CompatibleOrder (16 * k * certificateDenominator g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * certificateDenominator g k) • t) := by
    simp only [congr_iff_exists_smul_shift, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (CertificatePoint g k × CertificatePoint g k)) :
      (S.image Prod.swap : Set (CertificatePoint g k × CertificatePoint g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have bounded_images_form_sublattice (S : Finset (CertificatePoint g k × CertificatePoint g k)) :
    (∀ r ∈ Z, (∀ i, quadratic_packing_normal_form r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, AffineCompatible r x.2.1.2 p.1 p'.1 ∧ AffineCompatible r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : absoluteFixingGroup2 K, ∀ p ∈ S, ∃ p' ∈ S, c.AffineCompatible γ.1 p.1 p'.1 ∧
          c'.AffineCompatible γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [affineCompatible_iff h.injective hx.2.1 hγ, affineCompatible_iff h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [affineCompatible_iff h.injective hx.2.1 hγ, affineCompatible_iff h.injective hy.2.1 hγ]
      exact H ⟨γ, mem_subalgebra_of_basis_mem β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ AlgebraicClosureRat)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [IsLinearizable, double, bounded_images_form_sublattice, correspondence_iff_list_conditions h.injective hx.1 hx.2.1 hy.2.1,
    correspondence_iff_list_conditions h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.bounded_images_form_sublattice, l.forward, l.backward⟩

theorem ExplicitConstantsForm2.encoding_code_injective : Function.Injective (ExplicitConstantsForm2.encodingCode (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem initial_subset_mem {S : Finset (Finset (ExplicitConstantsForm2 n))} (h : S.Nonempty) : initialSubset S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.encodingCode) h
  have sum (a : Finset (ExplicitConstantsForm2 n)) : ∑ i ∈ a.image ExplicitConstantsForm2.encodingCode, 2 ^ i = ∑ x ∈ a, 2 ^ x.encodingCode :=
    Finset.sum_image ExplicitConstantsForm2.encoding_code_injective.injOn
  rwa [initialSubset, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective ExplicitConstantsForm2.encoding_code_injective (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end PeriodLatticeRealization.PeriodEncodingEnumeration
