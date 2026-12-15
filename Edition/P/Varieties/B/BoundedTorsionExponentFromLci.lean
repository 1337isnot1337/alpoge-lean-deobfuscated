/- Reading edition
Combines the good reduction inputs, the local complete intersection property of the
integral model and independence of complementary variables to bound the torsion exponent
of homogeneous forms modulo powers of π.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.N.NormalizedEvaluationOrderBounds
set_option autoImplicit false

open MvPolynomial IsLocalRing
namespace ProjectiveVarieties2.F
theorem bounded_torsion_exponent_of_lci : GoodReductionInputs → IntegralModelIsLci → ComplementVariablesIndependent → BoundedTorsionExponent := by
  intro o dimension hFactLeAck N n K _ _ O π I hIsDVR hTorsionEval hScaleChain st hom hWeightIdentity P ⟨hP, _, le, ⟨l, hl⟩, e, a, ha⟩ m
  have hIPrime : I.IsPrime := by
    obtain ⟨Q, p, q, -⟩ := hScaleChain.integral K (RingHom.id K)
    rw [show MvPolynomial.map (RingHom.id K) = RingHom.id (Poly2 N K) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at q
    exact (show Q = I from (Ideal.ext q).trans st) ▸ p
  have hKeyResult := dimension N n K O π I hIsDVR hTorsionEval hScaleChain st hom hWeightIdentity
  obtain ⟨J, hJDef⟩ : ∃ J, J = I.comap (MvPolynomial.map O.subtype) := ⟨_, rfl⟩
  have hMemJIff : ∀ p, p ∈ J ↔ MvPolynomial.map O.subtype p ∈ I := fun p => hJDef ▸ Iff.rfl
  have hJPrime : J.IsPrime := hJDef ▸ Ideal.comap_isPrime _ I
  beta_reduce at hKeyResult
  rw [← hJDef] at hKeyResult le ha ⊢
  obtain ⟨q, G, hG⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  have hGMemJ : ∀ j, G j ∈ J := fun j => hG.le (Submodule.subset_span ⟨j, rfl⟩)
  have gp : ∀ p, eval₂ ((algebraMap (Poly2 N O) P.ResidueField).comp C) (algebraMap (Poly2 N O) P.ResidueField ∘ X) p = 0 ↔ p ∈ P := fun p => by
    rw [← eval₂_comp_left, eval₂_eta, Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨ι, κ, h, h1, h2⟩ := hKeyResult q G hG _ _ _ ⟨fun z => hl (Ideal.algebraMap_residueField_eq_zero.1 (congrFun z l)), fun f u => (gp f).2 (le (Ideal.mem_sup_left (hG.le u)))⟩
  replace h2 := mt (gp _).2 h2
  have hXPowNotMem : ∀ e, X l ^ e ∉ P := fun e u => hl (hP.mem_of_pow_mem e u)
  have hr : ∀ r : O, residue O r = 0 ↔ π ∣ r := fun r => by rw [residue_eq_zero_iff, hTorsionEval.maximalIdeal_eq, Ideal.mem_span_singleton]
  refine Denominators.exists_saturation_exponent_bound hTorsionEval (Subtype.val : {i // i ∉ Set.range κ} → Fin N) (fun u => hIPrime.ne_top (I.eq_top_of_isUnit_mem ((hMemJIff _).1 u) ?_)) le hl (fun U u => ?_) (fun L _ φ i F => ?_) m
  · rw [map_C]
    exact (IsUnit.mk0 (O.subtype π) fun z => hTorsionEval.ne_zero (Subtype.ext z)).map C
  · have sj := MvPolynomial.map_surjective (σ := Fin N) (residue O) residue_surjective
    have hKerLe : RingHom.ker (MvPolynomial.map (σ := Fin N) (residue O)) ≤ P := fun f z => le (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ((C_dvd_iff_map_hom_eq_zero _ π hr f).2 z)))
    have hMemOfMapMem : ∀ f, MvPolynomial.map (residue O) f ∈ P.map (MvPolynomial.map (residue O)) → f ∈ P := fun f v => sup_le le_rfl hKerLe ((Ideal.comap_map_of_surjective _ sj P).le v)
    refine (C_dvd_iff_map_hom_eq_zero _ π hr U).2 (hFactLeAck N _ _ (fun j => MvPolynomial.map (residue O) (G (ι j))) κ _ (Ideal.map_isPrime_of_surjective sj hKerLe)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => Ideal.mem_map_of_mem _ (le (Ideal.mem_sup_left (hGMemJ _))))) (fun v => h2 (P.mul_mem_left h (hMemOfMapMem _ (Denominators.jacobianMinor_map (residue O) G ι κ ▸ v))))
      (fun f v => ?_) _ (by rw [← map_rename]; exact Ideal.mem_map_of_mem _ u))
    obtain ⟨f, rfl⟩ := sj f
    obtain ⟨r, w⟩ := (ha l).2.2 f (hMemOfMapMem f v) l
    obtain ⟨b, hbMem, _, c1, e1⟩ := Submodule.mem_sup.1 w
    refine ⟨MvPolynomial.map (residue O) (h * (X l ^ r * a l)), fun z => (hP.mem_or_mem (hMemOfMapMem _ z)).elim (fun z => h2 (P.mul_mem_right _ z)) fun z => (hP.mem_or_mem z).elim (hXPowNotMem r)
      fun z => hXPowNotMem e (by simpa using P.add_mem (ha l).2.1 z), ?_⟩
    rw [← map_mul, mul_assoc, mul_assoc, ← e1, mul_add, map_add, (C_dvd_iff_map_hom_eq_zero _ π hr _).1 ((Ideal.mem_span_singleton.1 c1).mul_left h), add_zero]
    exact (Ideal.span_le (I := (gen fun j => MvPolynomial.map (residue O) (G (ι j))).comap (MvPolynomial.map (residue O)))).2 (Set.range_subset_iff.2 fun j => Ideal.subset_span ⟨j, rfl⟩)
      ((Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft _ h) (gen (G ∘ ι)))).2 (Set.range_subset_iff.2 h1) (hG.ge hbMem))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : K →+* L, ψ.comp O.subtype = φ := ⟨IsFractionRing.lift i, RingHom.ext fun c => IsFractionRing.lift_algebraMap i c⟩
  have mm : ∀ p : Poly2 N O, MvPolynomial.map φ p = MvPolynomial.map ψ (MvPolynomial.map O.subtype p) := fun p => by rw [MvPolynomial.map_map, hψ]
  have _i : CharZero L := charZero_of_injective_ringHom ψ.injective
  obtain ⟨Q, hQ, mQ, -⟩ := hScaleChain.integral L ψ
  have hMapLe : I.map (MvPolynomial.map ψ) ≤ J.map (MvPolynomial.map φ) := Ideal.map_le_iff_le_comap.2 fun p u => by
    obtain ⟨d, c, d0, e⟩ := Denominators.den O.subtype (fun z => by
      obtain ⟨a, b, m, rfl⟩ := IsFractionRing.div_surjective O z
      have := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) m
      exact ⟨a, b, this, mul_div_cancel₀ _ this⟩) p
    have v := Ideal.mem_map_of_mem (MvPolynomial.map φ) ((hMemJIff c).2 (e ▸ I.mul_mem_left _ u))
    rw [mm, ← e, map_mul] at v
    exact (Ideal.unit_mul_mem_iff_mem _ (((IsUnit.mk0 _ d0).map C).map (MvPolynomial.map ψ))).1 v
  rcases Denominators.mem_or_exists_algebraic_relation o.latticeInput (fun j => MvPolynomial.map φ (G (ι j))) κ Q (fun j => (mQ _).2 fun _ => ⟨0, Ideal.mul_mem_left _ _ (by rw [mm]; exact Ideal.mem_map_of_mem _ ((hMemJIff _).1 (hGMemJ _)))⟩) (fun u => by
    obtain ⟨r, w⟩ := (mQ _).1 u l
    rw [Denominators.jacobianMinor_map, ← map_X φ, ← map_pow, ← map_mul, mm] at w
    exact (hP.mem_or_mem (le (Ideal.mem_sup_left ((hMemJIff _).2 (Denominators.flat ψ I w))))).elim (hXPowNotMem r) fun z => h2 (P.mul_mem_left h z)) F with u | ⟨u, u0, c, v⟩
  · exact ((mQ _).1 u l).imp fun _ w => .inl (hMapLe w)
  · exact ((mQ _).1 v l).imp fun _ w => .inr ⟨u, u0, c, hMapLe w⟩
end ProjectiveVarieties2.F
