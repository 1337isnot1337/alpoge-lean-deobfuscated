/- Reading edition
Constructs prime-indexed mean-zero filtrations satisfying simultaneous local place pairing
lower bounds, norm bounds, and distance estimates across a finite set of primes from
equivariant rationally approximable and polar families.
-/

module

public import P.ZeroEstimates.I.IndependentSectionMassDefect
public import P.ZeroEstimates.R.RationalApproximationOfFiniteBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.ZeroEstimates.D.DisjointSupportBoxSumApproximation
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.ZeroEstimates.D.DisjointSupportPairingMonotonicity

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

variable (w : Setup2)

theorem exists_local_approximants_with_norm_bounds (hI : AdaptedPathDistanceIdentity w.A) {Γ Index8 : Type} [Fintype Γ] [Fintype Index8] (Θ : Nat.Primes → Type)
    [∀ P, Fintype (Θ P)] [∀ P, Nonempty (Θ P)] (Ps : Finset Nat.Primes)
    (evalMap8 : (SampleDomain → Γ) → w.A.M.F) (hEquivariant4 : Eqv evalMap8) (hMeanZero9 : ∀ X, Uniform2 X → (evalMap8 X).mean2 = 0)
    {R D ε' ζ : ℝ}
    (hy₀ : ∀ X, Uniform2 X → ∃ y₀, IsRat w.d y₀ R D ∧ dist y₀ (evalMap8 X) ≤ ε') (hζ : ∀ X, Uniform2 X → norm2 (evalMap8 X) ≤ ζ)
    (t : Nat.Primes → (SampleDomain → Γ × Index8) → w.A.M.F) (ht : ∀ P, EquivariantPolarFamily (t P))
    (htp : ∀ P E, Uniform2 E → InAdaptedPathRange w.A (t P E))
    (r : (P : Nat.Primes) → (SampleDomain → Θ P) → w.A.M.F) (hr : ∀ P, Eqv (r P))
    (hr0 : ∀ P G, Uniform2 G → (r P G).mean2 = 0) (γ ϱ : Nat.Primes → ℝ)
    (hγ : ∀ P ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index8) (G : SampleDomain → Θ P), Uniform2 (pair2 (pair2 X Rx) G) →
      γ P ≤ (w.A.pl P).b (evalMap8 X) ((w.A.pl P).nu2 (t P (pair2 X Rx) ⊞₂ r P G)))
    (hGammaLe10 : ∀ P ∈ Ps, ∀ (X : SampleDomain → Γ) (Rx : SampleDomain → Index8) (G : SampleDomain → Θ P), Uniform2 (pair2 (pair2 X Rx) G) →
      norm2 (t P (pair2 X Rx) ⊞₂ r P G) ≤ ϱ P ∧ norm2 (r P G) ≤ ϱ P)
    {N : ℕ} (hN : 1 ≤ N) (inputVars : Fin N → SampleDomain → Γ) (auxVar2 : Fin N → SampleDomain → Index8)
    (hU : Uniform2 fun ω i => (inputVars i ω, auxVar2 i ω))
    (I : Fin N → Finset CoordSlot) (hIn : ∀ i, DependsOn (pair2 (inputVars i) (auxVar2 i)) (I i : Set CoordSlot))
    (hId : Pairwise fun i j => Disjoint (I i) (I j)) (ν : ArithmeticModel.LocalPointData w.A)
    (hNuEq7 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu2 (coneSum Finset.univ fun i => t P (pair2 (inputVars i) (auxVar2 i)))) :
    ∃ (y : Fin N → w.A.M.F) (x : Nat.Primes → w.A.M.F), (∀ P ∈ Ps, 0 ≤ ϱ P) ∧
      (∀ i, IsRat w.d (y i) R D) ∧
      dist (coneSum Finset.univ y) (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ε' ∧
      norm2 (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ζ ∧ (∀ P, (x P).mean2 = 0) ∧
      (∀ P ∈ Ps, ∀ i, γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).nu2 (x P))) ∧
      (∀ P ∈ Ps, norm2 (x P) ≤ 3 * N * ϱ P) ∧
      (∀ P ∈ Ps, dist ((w.A.pl P).nu2 (x P)) (ν.n P) ≤ ϱ P) := by
  obtain ⟨hUFirst, hUSecond⟩ := (nondegenerate_family_iff (E := fun i => pair2 (inputVars i) (auxVar2 i))).mp hU
  obtain ⟨y, hyR, hyAux, hyb, hyo⟩ := exists_orthogonal_approximants w evalMap8 hEquivariant4 hMeanZero9 hy₀ hN inputVars auxVar2 hU I hIn hId
  classical
  choose G J hJAux2 hGMem12 hJSpec14 using fun P => exists_disjoint_uniform_copy (Θ P) (Finset.univ.biUnion I)
  have hGDependsOn : ∀ P, DependsOn (G P) (J P : Set CoordSlot) := fun P => Locality.dependsOn_of_copySupport_is (hJSpec14 P)
  have hJointDepends : DependsOn (fun ω i => (inputVars i ω, auxVar2 i ω)) ((Finset.univ.biUnion I : Finset CoordSlot) : Set CoordSlot) :=
    fun ω ω' h => funext fun i => hIn i fun n hn =>
      h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_coe.mp hn⟩))
  have hGIndepPairs : ∀ P, Indep (G P) fun ω i => (inputVars i ω, auxVar2 i ω) := fun P =>
    indep_of_disjoint_supports (hGDependsOn P) hJointDepends (hJAux2 P).symm
  have hNondegTriple : ∀ P i, Uniform2 (pair2 (pair2 (inputVars i) (auxVar2 i)) (G P)) := fun P i =>
    nondegenerate_pair_iff.mpr ⟨hUFirst i, hGMem12 P, ((hGIndepPairs P).symm.mono (fun ω ω' h => by
      have := congrFun h i; exact this) (fun ω ω' h => h))⟩
  have hRhoNonneg : ∀ P ∈ Ps, 0 ≤ ϱ P := by
    intro P hP
    have i0 : Fin N := ⟨0, hN⟩
    exact le_trans (normOf_nonneg _) (hGammaLe10 P hP (inputVars i0) (auxVar2 i0) (G P) (hNondegTriple P i0)).2
  have hZT : ∀ α, determinedBy (pair2 (inputVars α) (auxVar2 α)) (fun ω i => (inputVars i ω, auxVar2 i ω)) := fun α ω ω' h => congrFun h α
  have hPairsIndepG : ∀ P, Indep (fun ω α => pair2 (inputVars α) (auxVar2 α) ω) (G P) := fun P => (hGIndepPairs P).symm
  let K : Fin N → Set w.A.M.F := fun α => {u | Invariant2 (pair2 (inputVars α) (auxVar2 α)) u ∧ u.mean2 = 0}
  have hK : ∀ α, IsBoxCone (K α) := fun α =>
    ⟨⟨(stabilizer_fixed_closed_subcone _).1.zero, Filtration2.first_moment_eq_zero2⟩, fun c u hu => ⟨(stabilizer_fixed_closed_subcone _).1.smul c u hu.1, by
      rw [Filtration2.degree_smul, hu.2, mul_zero]⟩, fun u hu v hv => ⟨(stabilizer_fixed_closed_subcone _).1.box u hu.1 v hv.1, by
      rw [Filtration2.degree_box, hu.2, hv.2, add_zero]⟩⟩
  have hKN : ∀ α, ∀ u ∈ K α, InFixedPolar u ∧ Invariant2 (pair2 (inputVars α) (auxVar2 α)) u := fun α u hu => ⟨polar_of_firstMoment_eq_zero hu.2, hu.1⟩
  have h0K : ∀ α, (0 : w.A.M.F) ∈ K α := fun α => (hK α).zero
  have htMemK : ∀ P α, t P (pair2 (inputVars α) (auxVar2 α)) ∈ K α := fun P α =>
    ⟨(ht P).eqv.perm_apply_eq_of_fixes_torsion (hUFirst α), ((ht P).outputNode _ (hUFirst α)).mean2⟩
  have hImageMemK : ∀ α, evalMap8 (inputVars α) ∈ K α := fun α =>
    ⟨(hEquivariant4.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.mp (hUFirst α)).1).mono (fun ω ω' h => congrArg Prod.fst h), hMeanZero9 _ (nondegenerate_pair_iff.mp (hUFirst α)).1⟩
  have hBoxSumZero : coneSum (Finset.univ : Finset (Fin N)) (fun _ => (0 : w.A.M.F)) = 0 := DigitPartitions.finsetBoxSum_eq_zero fun _ _ => rfl
  have hrFixed : ∀ P, Invariant2 (G P) (r P (G P)) := fun P => (hr P).perm_apply_eq_of_fixes_torsion (hGMem12 P)
  have hrFirstMomentZero : ∀ P, (r P (G P)).mean2 = 0 := fun P => hr0 P (G P) (hGMem12 P)
  have hZeroFixed : ∀ P, Invariant2 (G P) (0 : w.A.M.F) := fun P => (stabilizer_fixed_closed_subcone _).1.zero
  have i0 : Fin N := ⟨0, hN⟩
  have hZetaNonneg : 0 ≤ ζ := le_trans (normOf_nonneg _) (hζ _ (nondegenerate_pair_iff.mp (hUFirst i0)).1)
  have hb : norm2 (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ≤ √N * ζ := by
    have primeTwo : Nat.Primes := ⟨2, Nat.prime_two⟩
    have h := (indep_sum_with_extra_factor hUSecond (hPairsIndepG primeTwo) hK hKN (x := fun i => evalMap8 (inputVars i)) (x' := fun _ => 0) hImageMemK h0K (hZeroFixed primeTwo)
      (hZeroFixed primeTwo)).2.1
    simp only [hBoxSumZero, box_zero, dist_self] at h
    have hs : ∑ i, dist (evalMap8 (inputVars i)) 0 ^ 2 ≤ N * ζ ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ =>
        pow_le_pow_left₀ (normOf_nonneg _) (hζ _ (nondegenerate_pair_iff.mp (hUFirst i)).1) 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hsq : norm2 (coneSum Finset.univ fun i => evalMap8 (inputVars i)) ^ 2 ≤ (√N * ζ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      show dist _ 0 ^ 2 ≤ _
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by positivity) |>.2
  refine ⟨y, fun P => (coneSum Finset.univ fun i => t P (pair2 (inputVars i) (auxVar2 i))) ⊞₂ r P (G P), hRhoNonneg, hyR, hyb, hb,
    ?_, ?_, ?_, ?_⟩
  · intro P
    have := (indep_sum_with_extra_factor hUSecond (hPairsIndepG P) hK hKN (x := fun i => t P (pair2 (inputVars i) (auxVar2 i))) (x' := fun _ => 0)
      (htMemK P) h0K (hrFixed P) (hZeroFixed P)).1
    rw [Filtration2.degree_box, this.mean2, hrFirstMomentZero, add_zero]
  · intro P hP i
    have hyFirstMomentZero : (y i).mean2 = 0 := (hyR i).mean
    have hXFirstMomentZero : (evalMap8 (inputVars i)).mean2 = 0 := hMeanZero9 _ (nondegenerate_pair_iff.mp (hUFirst i)).1
    have hSumFirstMomentZero : (t P (pair2 (inputVars i) (auxVar2 i)) ⊞₂ r P (G P)).mean2 = 0 := by
      rw [Filtration2.degree_box, (htMemK P i).2, hrFirstMomentZero, add_zero]
    have hlip := abs_pairing_sub_le_dist_left (w.A.pl P) hyFirstMomentZero hXFirstMomentZero (((w.A.pl P).center_properties
      (t P (pair2 (inputVars i) (auxVar2 i)) ⊞₂ r P (G P)) 0).2.1)
    rw [(w.A.pl P).dist_center_origin, centered_of_first_moment_zero hSumFirstMomentZero] at hlip
    have hn := (hGammaLe10 P hP (inputVars i) (auxVar2 i) (G P) (hNondegTriple P i)).1
    have hε : 0 ≤ ε' := le_trans dist_nonneg (hyAux i)
    have hm : dist (y i) (evalMap8 (inputVars i)) * norm2 (t P (pair2 (inputVars i) (auxVar2 i)) ⊞₂ r P (G P)) ≤ ε' * ϱ P :=
      mul_le_mul (hyAux i) hn (normOf_nonneg _) hε
    have hg := hγ P hP (inputVars i) (auxVar2 i) (G P) (hNondegTriple P i)
    have h1 : γ P - ε' * ϱ P ≤ (w.A.pl P).b (y i) ((w.A.pl P).nu2 (t P (pair2 (inputVars i) (auxVar2 i)) ⊞₂ r P (G P))) := by
      have := (abs_le.mp hlip).1
      linarith
    refine h1.trans ?_
    have huf : ∀ j, Invariant2 (restrictTo (I j)) (t P (pair2 (inputVars j) (auxVar2 j))) := fun j =>
      (htMemK P j).1.mono (RenamingInvariance.pair_index_mutual_dependence (hIn j))
    have hρ : Invariant2 (restrictTo (J P)) (r P (G P)) := (hrFixed P).mono (RenamingInvariance.pair_index_mutual_dependence (hGDependsOn P))
    have hJI : ∀ j, Disjoint (J P) (I j) := fun j =>
      ((hJAux2 P).symm).mono_right (Finset.subset_biUnion_of_mem I (Finset.mem_univ j))
    exact b_single_le_folded_sum hI P hyFirstMomentZero (fun j => t P (pair2 (inputVars j) (auxVar2 j))) I (fun j => htp P _ (hUFirst j)) huf
      (fun j => (htMemK P j).2) i (fun j hj => hyo i j (Ne.symm hj) _ (htMemK P j).1) (J P) (r P (G P)) hρ (hrFirstMomentZero P)
      Finset.univ.toList (Finset.mem_toList.mpr (Finset.mem_univ i)) (Finset.nodup_toList _)
      (fun j _ => hJI j) ((Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => hId hab)
  · intro P hP
    have hsum := (indep_sum_with_extra_factor hUSecond (hPairsIndepG P) hK hKN (x := fun i => t P (pair2 (inputVars i) (auxVar2 i))) (x' := fun _ => 0)
      (htMemK P) h0K (hrFixed P) (hZeroFixed P)).2.1
    simp only [hBoxSumZero, box_zero] at hsum
    have htDistSqLe : ∀ i, dist (t P (pair2 (inputVars i) (auxVar2 i))) 0 ^ 2 ≤ ϱ P ^ 2 := by
      intro i
      have hi : Indep (pair2 (inputVars i) (auxVar2 i)) (G P) := (hGIndepPairs P).symm.mono (hZT i) (fun ω ω' h => h)
      have hZeroInFixedPolar : InFixedPolar (0 : w.A.M.F) := polar_of_firstMoment_eq_zero Filtration2.first_moment_eq_zero2
      have h2 := (indep_product_formulas (x := t P (pair2 (inputVars i) (auxVar2 i))) (x' := 0)
        (y := r P (G P)) (y' := 0) hi (hKN i _ (htMemK P i)).1 hZeroInFixedPolar (by rw [box_zero]; exact (hKN i _ (htMemK P i)).1)
        (htMemK P i).1 (stabilizer_fixed_closed_subcone _).1.zero (hrFixed P) (hZeroFixed P)).1
      simp only [box_zero] at h2
      have hn := (hGammaLe10 P hP (inputVars i) (auxVar2 i) (G P) (hNondegTriple P i)).1
      have hn2 : dist (t P (pair2 (inputVars i) (auxVar2 i)) ⊞₂ r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
        pow_le_pow_left₀ (normOf_nonneg _) hn 2
      nlinarith [sq_nonneg (dist (r P (G P)) 0)]
    have hrDistSqLe : dist (r P (G P)) 0 ^ 2 ≤ ϱ P ^ 2 :=
      pow_le_pow_left₀ (normOf_nonneg _) (hGammaLe10 P hP (inputVars i0) (auxVar2 i0) (G P) (hNondegTriple P i0)).2 2
    have hs : ∑ i, dist (t P (pair2 (inputVars i) (auxVar2 i))) 0 ^ 2 ≤ N * ϱ P ^ 2 := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => htDistSqLe i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hsq : norm2 ((coneSum Finset.univ fun i => t P (pair2 (inputVars i) (auxVar2 i))) ⊞₂ r P (G P)) ^ 2 ≤ (3 * N * ϱ P) ^ 2 := by
      show dist _ 0 ^ 2 ≤ _
      have e : dist ((coneSum Finset.univ fun i => t P (pair2 (inputVars i) (auxVar2 i))) ⊞₂ r P (G P)) 0 ^ 2 =
          ∑ i, dist (t P (pair2 (inputVars i) (auxVar2 i))) 0 ^ 2 + dist (r P (G P)) 0 ^ 2 := hsum
      have hq : 0 ≤ ϱ P ^ 2 := sq_nonneg _
      have hN2 : (N : ℝ) ≤ N ^ 2 := by nlinarith
      have a1 : (N : ℝ) * ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := mul_le_mul_of_nonneg_right hN2 hq
      have a2 : ϱ P ^ 2 ≤ N ^ 2 * ϱ P ^ 2 := by nlinarith
      have a3 : (3 * N * ϱ P) ^ 2 = 9 * (N ^ 2 * ϱ P ^ 2) := by ring
      rw [e, a3]
      nlinarith
    exact abs_le_of_sq_le_sq' hsq (by have := hRhoNonneg P hP; positivity) |>.2
  · intro P hP
    have hIndepSum := (indep_sum_with_extra_factor hUSecond (hPairsIndepG P) hK hKN (x := fun i => t P (pair2 (inputVars i) (auxVar2 i))) (x' := fun _ => 0)
      (htMemK P) h0K (hrFixed P) (hZeroFixed P)).1
    have hSumFixed : Invariant2 (fun ω i => (inputVars i ω, auxVar2 i ω)) (coneSum Finset.univ fun i => t P (pair2 (inputVars i) (auxVar2 i))) :=
      (stabilizer_fixed_closed_subcone _).1.coneSum fun i _ => (htMemK P i).1.mono (hZT i)
    have hc := (dist_box_and_assoc_of_indep (hPairsIndepG P) hIndepSum hSumFixed (hrFixed P) (hZeroFixed P)).1
    rw [box_zero] at hc
    rw [hNuEq7 P hP]
    refine le_trans ((w.A.pl P).center_properties _ _).1 ?_
    rw [centered_of_first_moment_zero (by rw [Filtration2.degree_box, hIndepSum.mean2, hrFirstMomentZero, add_zero]), centered_of_first_moment_zero hIndepSum.mean2, hc]
    exact (hGammaLe10 P hP (inputVars i0) (auxVar2 i0) (G P) (hNondegTriple P i0)).2

end ZeroEstimates
