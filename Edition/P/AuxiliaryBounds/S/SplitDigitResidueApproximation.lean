/- Reading edition
Expresses ring images of integer lifts via basis sums, proves a surjective basis
evaluation, and splits a nondegenerate lift into two digit blocks whose shifted residues
are approximated with small error.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.I.IndependentCopiesByCoordinateRenaming
public import P.AuxiliaryBounds.C.CoupledModularShearApproximation
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.ZeroEstimates.T.TriangularModularRecursion

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace SplitDigitLift

theorem ringHom_integerLift_eq_sum {m q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : ResidueVector D q) :
    ρ (lift2 b x) = ∑ j, ρ (b j) * (((x j).val : ℤ) : ZMod m) := by
  unfold lift2
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

theorem repr_integer_lift3 {q : ℕ} (b : Module.Basis D ℤ O) (x : ResidueVector D q) (j : D) :
    b.repr (lift2 b x) j = ((x j).val : ℤ) := by
  unfold lift2
  rw [Module.Basis.repr_sum_self]

theorem shiftByElement_neg_natCast_apply {q q' : ℕ} (b : Module.Basis D ℤ O) (x : ResidueVector D q) (y : ResidueVector D q') (v : ℕ) (j : D) :
    shiftByElement b x (-(v : ℤ) • lift2 b y) j = x j + ((-(v : ℤ) * ((y j).val : ℤ) : ℤ) : ZMod q) := by
  show x j + ((b.repr (-(v : ℤ) • lift2 b y) j : ℤ) : ZMod q) = _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, repr_integer_lift3]

theorem prob_rename_eq {Γ : Type} (g : RenamingGroup) {Z : SampleDomain → Γ} (hDataZ : Loc Z) (P : Γ → Prop) :
    prob (fun ω => P (rename2 g Z ω)) = prob (fun ω => P (Z ω)) :=
  prob_rename g (hDataZ.comp P)

theorem sum_ringHom_basis_repr_one {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) = 1 := by
  have h := congrArg ρ (b.sum_repr (1 : O))
  rw [map_sum, map_one ρ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

def hCons {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : (D → ZMod m × ZMod m) →+ ZMod m × ZMod m where
  toFun x := (∑ j, ρ (b j) * (x j).1, ∑ j, ρ (b j) * (x j).2)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, mul_add, Finset.sum_add_distrib, Prod.mk_add_mk]

theorem basisPairEval_surjective {m : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) :
    Function.Surjective (hCons b ρ) := by
  intro a
  refine ⟨fun j => (a.1 * ((b.repr (1 : O) j : ℤ) : ZMod m), a.2 * ((b.repr (1 : O) j : ℤ) : ZMod m)), ?_⟩
  have key : ∀ t : ZMod m, ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) = t := by
    intro t
    rw [show ∑ j, ρ (b j) * (t * ((b.repr (1 : O) j : ℤ) : ZMod m)) =
        t * ∑ j, ρ (b j) * ((b.repr (1 : O) j : ℤ) : ZMod m) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring, sum_ringHom_basis_repr_one, mul_one]
  exact Prod.ext (key a.1) (key a.2)

end SplitDigitLift

open SplitDigitLift

theorem exists_split_lift_residue_approx (b : Module.Basis D ℤ O) [Nonempty D] {q productPowerCoeffMatrix k q₀ q' : ℕ} [NeZero q] [NeZero q₀]
    [NeZero q'] (hb : 2 ≤ productPowerCoeffMatrix) (hbq : productPowerCoeffMatrix ^ 4 ≤ q) (hq₀ : q₀ = Nat.sqrt q * productPowerCoeffMatrix) (hq' : q' = q / Nat.sqrt q)
    {L : SampleDomain → ResidueVector D q} (hL : Uniform2 L) :
    ∃ (X : SampleDomain → ResidueVector D q₀) (Y : SampleDomain → ResidueVector D q'), Uniform2 (pair2 X Y) ∧
      ∀ (m : ℕ) [NeZero m], m ≤ productPowerCoeffMatrix → ∀ ρ : O →+* ZMod m, ∃ E E₀ : SampleDomain → ZMod m,
        Uniform2 (pair2 E E₀) ∧ Indep E₀ (pair2 L E) ∧
        prob (fun ω => E ω ≠ ρ (lift2 b (L ω))) ≤ Fintype.card D * (m : ℝ) / q ∧
        prob (fun ω => E₀ ω ≠ ρ (lift2 b (Y ω))) ≤ 3 * Fintype.card D * (m : ℝ) / productPowerCoeffMatrix ∧
        ∀ v : ℕ, v ≤ k → prob (fun ω => E ω - ((Nat.sqrt q + v : ℕ) : ZMod m) * E₀ ω ≠
          ρ (lift2 b (shiftByElement b (X ω) (-(v : ℤ) • lift2 b (Y ω))))) ≤
            Fintype.card D * (6 * (m : ℝ) + 2 * k) / productPowerCoeffMatrix := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty D›
  have hLFamily := (nondegenerate_family_iff (E := fun j ω => L ω j)).1 hL
  obtain ⟨ℓ, hEllEq⟩ : ∃ ℓ : SampleDomain → ZMod q, ℓ = fun ω => L ω j₀ := ⟨_, rfl⟩
  have hℓ : Uniform2 ℓ := hEllEq ▸ hLFamily.1 j₀
  obtain ⟨X₁, Y₁, hXYNondeg, hE⟩ := exists_modular_pair_for_shears (k := k) hb hbq hq₀ hq' hℓ
  have hExistsE := fun i : Fin productPowerCoeffMatrix => hE (i.val + 1) i.isLt
  choose E E₀ hNondegPair13 using hExistsE
  have hX₁ : Loc X₁ := (nondegenerate_pair_iff.1 hXYNondeg).1.1
  have hLocYOne : Loc Y₁ := (nondegenerate_pair_iff.1 hXYNondeg).2.1.1
  have hLocE : ∀ i, Loc (E i) := fun i => (nondegenerate_pair_iff.1 (hNondegPair13 i).1).1.1
  have hLocEZero : ∀ i, Loc (E₀ i) := fun i => (nondegenerate_pair_iff.1 (hNondegPair13 i).1).2.1.1
  have hLocTuple : Loc (pair2 X₁ (pair2 Y₁ (fun ω i => pair2 (E i) (E₀ i) ω))) :=
    hX₁.pair2 (hLocYOne.pair2 (Loc.stack fun i => (hNondegPair13 i).1.1))
  obtain ⟨g, hGProp, hGCond, -⟩ := exists_indep_renamings_matching (L := fun j ω => L ω j) hL (Z := fun _ : SampleDomain => ())
    (FiniteProbability.indep_const_unit hL.1) hℓ hLocTuple
  have hMutIndepTuple : mutuallyIndep fun j => rename2 (g j) (pair2 X₁ (pair2 Y₁ (fun ω i => pair2 (E i) (E₀ i) ω))) :=
    mutuallyIndep_comp hGCond (fun _ => Prod.snd)
  refine ⟨fun ω j => rename2 (g j) X₁ ω, fun ω j => rename2 (g j) Y₁ ω, ?_, ?_⟩
  · have hT : Uniform2 fun ω j => pair2 (rename2 (g j) X₁) (rename2 (g j) Y₁) ω :=
      nondegenerate_family_iff.2 ⟨fun j => hXYNondeg.rename2 (g j), mutuallyIndep_comp hMutIndepTuple (fun _ w => (w.1, w.2.1))⟩
    let e : (D → ZMod q₀ × ZMod q') ≃ (D → ZMod q₀) × (D → ZMod q') :=
      { toFun := fun f => (fun j => (f j).1, fun j => (f j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Locality.nondegenerate_comp_equiv hT e
  intro m _ hm ρ
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by have := NeZero.pos m; omega⟩
  obtain ⟨hU, hI, h1, h2, h3⟩ := hNondegPair13 ⟨i, hm⟩
  have hMutIndepPair : mutuallyIndep fun j => pair2 (rename2 (g j) (E ⟨i, hm⟩)) (rename2 (g j) (E₀ ⟨i, hm⟩)) :=
    mutuallyIndep_comp hMutIndepTuple (fun _ w => w.2.2 ⟨i, hm⟩)
  refine ⟨fun ω => ∑ j, ρ (b j) * rename2 (g j) (E ⟨i, hm⟩) ω,
    fun ω => ∑ j, ρ (b j) * rename2 (g j) (E₀ ⟨i, hm⟩) ω, ?_, ?_, ?_, ?_, ?_⟩
  · have hP : Uniform2 fun ω j => pair2 (rename2 (g j) (E ⟨i, hm⟩)) (rename2 (g j) (E₀ ⟨i, hm⟩)) ω :=
      nondegenerate_family_iff.2 ⟨fun j => hU.rename2 (g j), hMutIndepPair⟩
    exact hP.comp (uniform_fibers_surjective_add_hom (hCons b ρ) (basisPairEval_surjective b ρ))
  · have hIndepEZero : ∀ j, Indep (rename2 (g j) (E₀ ⟨i, hm⟩)) (pair2 (fun ω => L ω j) (rename2 (g j) (E ⟨i, hm⟩))) := by
      intro j
      have hj : Indep (rename2 (g j) (E₀ ⟨i, hm⟩)) (pair2 (rename2 (g j) ℓ) (rename2 (g j) (E ⟨i, hm⟩))) := by
        refine (hI.rename2 (g j)).mono (Locality.factors_through_self _) ?_
        intro ω ω' h
        have h' : ((((ℓ ((g j).1.symm ω)).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω)) =
            ((((ℓ ((g j).1.symm ω')).val : ℕ) : ℤ), E ⟨i, hm⟩ ((g j).1.symm ω')) := h
        have e1 := congrArg Prod.fst h'
        have e2 := congrArg Prod.snd h'
        simp only at e1 e2
        show (ℓ ((g j).1.symm ω), E ⟨i, hm⟩ ((g j).1.symm ω)) = (ℓ ((g j).1.symm ω'), E ⟨i, hm⟩ ((g j).1.symm ω'))
        rw [ZMod.val_injective _ (by exact_mod_cast e1 : (ℓ ((g j).1.symm ω)).val = (ℓ ((g j).1.symm ω')).val), e2]
      rwa [hGProp j] at hj
    have hAB : mutuallyIndep fun j => pair2 (rename2 (g j) (E₀ ⟨i, hm⟩)) (pair2 (fun ω => L ω j) (rename2 (g j) (E ⟨i, hm⟩))) :=
      mutuallyIndep_comp hGCond (fun _ p => ((p.2.2.2 ⟨i, hm⟩).2, (p.1, (p.2.2.2 ⟨i, hm⟩).1)))
    refine (indep_families_of_indep_pairs hAB hIndepEZero).mono ?_ ?_
    · intro ω ω' h
      exact congrArg (fun t : D → ZMod (i + 1) => ∑ j, ρ (b j) * t j) h
    · intro ω ω' h
      exact Prod.ext (funext fun j => congrArg Prod.fst (congrFun h j))
        (congrArg (fun t : D → ZMod q × ZMod (i + 1) => ∑ j, ρ (b j) * (t j).2) h)
  · calc prob (fun ω => ∑ j, ρ (b j) * rename2 (g j) (E ⟨i, hm⟩) ω ≠ ρ (lift2 b (L ω)))
        ≤ prob (fun ω => ∃ j ∈ Finset.univ, rename2 (g j) (E ⟨i, hm⟩) ω ≠
            (((rename2 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) := by
          refine FiniteProbability.prob_mono fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [ringHom_integerLift_eq_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j), congrFun (hGProp j) ω]
      _ ≤ ∑ j, prob (fun ω => rename2 (g j) (E ⟨i, hm⟩) ω ≠ (((rename2 (g j) ℓ ω).val : ℤ) : ZMod (i + 1))) :=
          measure_finset_exists_le_sum _ _
      _ = ∑ _j : D, prob (fun ω => E ⟨i, hm⟩ ω ≠ project2 (i + 1) (PrimeCoordinates.lift2 ℓ) ω) :=
          Finset.sum_congr rfl fun j _ => prob_rename_eq (g j) ((hLocE ⟨i, hm⟩).pair2 hℓ.1)
            (fun p : ZMod (i + 1) × ZMod q => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, ((i + 1 : ℕ) : ℝ) / q := Finset.sum_le_sum fun _ _ => h1
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · calc prob (fun ω => ∑ j, ρ (b j) * rename2 (g j) (E₀ ⟨i, hm⟩) ω ≠ ρ (lift2 b (fun j => rename2 (g j) Y₁ ω)))
        ≤ prob (fun ω => ∃ j ∈ Finset.univ, rename2 (g j) (E₀ ⟨i, hm⟩) ω ≠
            (((rename2 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) := by
          refine FiniteProbability.prob_mono fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [ringHom_integerLift_eq_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hc j (Finset.mem_univ j)]
      _ ≤ ∑ j, prob (fun ω => rename2 (g j) (E₀ ⟨i, hm⟩) ω ≠ (((rename2 (g j) Y₁ ω).val : ℤ) : ZMod (i + 1))) :=
          measure_finset_exists_le_sum _ _
      _ = ∑ _j : D, prob (fun ω => E₀ ⟨i, hm⟩ ω ≠ project2 (i + 1) (PrimeCoordinates.lift2 Y₁) ω) :=
          Finset.sum_congr rfl fun j _ => prob_rename_eq (g j) ((hLocEZero ⟨i, hm⟩).pair2 hLocYOne)
            (fun p : ZMod (i + 1) × ZMod q' => p.1 ≠ (((p.2.val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, 3 * ((i + 1 : ℕ) : ℝ) / productPowerCoeffMatrix := Finset.sum_le_sum fun _ _ => h2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  · intro v hVCond
    calc prob (fun ω => ∑ j, ρ (b j) * rename2 (g j) (E ⟨i, hm⟩) ω -
          ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * ∑ j, ρ (b j) * rename2 (g j) (E₀ ⟨i, hm⟩) ω ≠
          ρ (lift2 b (shiftByElement b (fun j => rename2 (g j) X₁ ω) (-(v : ℤ) • lift2 b (fun j => rename2 (g j) Y₁ ω)))))
        ≤ prob (fun ω => ∃ j ∈ Finset.univ, rename2 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * rename2 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((rename2 (g j) X₁ ω + ((-(v : ℤ) * ((rename2 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) := by
          refine FiniteProbability.prob_mono fun ω h => ?_
          by_contra hc
          push_neg at hc
          apply h
          rw [ringHom_integerLift_eq_sum]
          simp only [shiftByElement_neg_natCast_apply]
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          linear_combination ρ (b j) * hc j (Finset.mem_univ j)
      _ ≤ ∑ j, prob (fun ω => rename2 (g j) (E ⟨i, hm⟩) ω -
            ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * rename2 (g j) (E₀ ⟨i, hm⟩) ω ≠
            ((((rename2 (g j) X₁ ω + ((-(v : ℤ) * ((rename2 (g j) Y₁ ω).val : ℤ) : ℤ) : ZMod q₀)).val : ℤ)) :
              ZMod (i + 1))) :=
          measure_finset_exists_le_sum _ _
      _ = ∑ _j : D, prob (fun ω => E ⟨i, hm⟩ ω - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * E₀ ⟨i, hm⟩ ω ≠
            project2 (i + 1) (PrimeCoordinates.lift2 (shift2 X₁ fun ω' => -(v : ℤ) * PrimeCoordinates.lift2 Y₁ ω')) ω) :=
          Finset.sum_congr rfl fun j _ => prob_rename_eq (g j) ((hLocE ⟨i, hm⟩).pair2 ((hLocEZero ⟨i, hm⟩).pair2 (hX₁.pair2 hLocYOne)))
            (fun p : ZMod (i + 1) × ZMod (i + 1) × ZMod q₀ × ZMod q' => p.1 - ((Nat.sqrt q + v : ℕ) : ZMod (i + 1)) * p.2.1 ≠
              ((((p.2.2.1 + ((-(v : ℤ) * ((p.2.2.2.val : ℤ)) : ℤ) : ZMod q₀)).val : ℤ)) : ZMod (i + 1)))
      _ ≤ ∑ _j : D, (6 * ((i + 1 : ℕ) : ℝ) + 2 * k) / productPowerCoeffMatrix := Finset.sum_le_sum fun _ _ => h3 v hVCond
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ZeroEstimates.Field
