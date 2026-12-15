/- Reading edition
Defines subfield coordinate conditions, proves spanning results for products of evaluation
kernel powers, and computes the codimension of elements scalar modulo an ideal.
-/

import P.GeometricBounds.L.LaurentPlaneModelInterface

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {ι A : Type} [CommRing A] [Algebra ℂ A] (e : Module.Basis ι ℂ A) (K : Subfield ℂ)

def HasCoordsIn (y : A) : Prop := ∀ i, e.repr y i ∈ K

def IsSpannedByCoordsIn (I : Ideal A) : Prop := ∀ y ∈ I, y ∈ Submodule.span ℂ {w | w ∈ I ∧ HasCoordsIn e K w}

variable {e K}

namespace HasCoordsIn

private theorem zero23 : HasCoordsIn e K 0 := fun i => by simp

private theorem add {y z : A} (hy : HasCoordsIn e K y) (hz : HasCoordsIn e K z) : HasCoordsIn e K (y + z) := fun i => by
  rw [map_add, Finsupp.add_apply]
  exact K.add_mem (hy i) (hz i)

private theorem sub2 {y z : A} (hy : HasCoordsIn e K y) (hz : HasCoordsIn e K z) : HasCoordsIn e K (y - z) := fun i => by
  rw [map_sub, Finsupp.sub_apply]
  exact K.sub_mem (hy i) (hz i)

private theorem smul {c : ℂ} {y : A} (hc : c ∈ K) (hy : HasCoordsIn e K y) : HasCoordsIn e K (c • y) := fun i => by
  rw [map_smul, Finsupp.smul_apply]
  exact K.mul_mem hc (hy i)

private theorem finset_sum16 {κ : Type} {s : Finset κ} {v : κ → A} (h : ∀ j ∈ s, HasCoordsIn e K (v j)) :
    HasCoordsIn e K (∑ j ∈ s, v j) :=
  Finset.sum_induction v (HasCoordsIn e K) (fun _ _ => add) zero23 h

private theorem basis8 (j : ι) : HasCoordsIn e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

end HasCoordsIn

private theorem sum_repr_smul_eq (e : Module.Basis ι ℂ A) (y : A) : ∑ i ∈ (e.repr y).support, e.repr y i • e i = y :=
  e.linearCombination_repr y

private theorem HasCoordsIn.mul (hm : ∀ i j, HasCoordsIn e K (e i * e j)) {y z : A} (hy : HasCoordsIn e K y)
    (hz : HasCoordsIn e K z) : HasCoordsIn e K (y * z) := by
  rw [← sum_repr_smul_eq e y, ← sum_repr_smul_eq e z, Finset.sum_mul_sum]
  refine HasCoordsIn.finset_sum16 fun i _ => HasCoordsIn.finset_sum16 fun j _ => ?_
  rw [smul_mul_smul_comm]
  exact HasCoordsIn.smul (K.mul_mem (hy i) (hz j)) (hm i j)

private theorem coeffSpan_top : IsSpannedByCoordsIn e K ⊤ := fun y _ => by
  rw [← sum_repr_smul_eq e y]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, HasCoordsIn.basis8 i⟩)

private theorem ker_spanned_of_basis_values_mem (h₁ : HasCoordsIn e K 1) (x : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) :
    IsSpannedByCoordsIn e K (RingHom.ker x) := fun y hy => by
  have h : y = ∑ i ∈ (e.repr y).support, e.repr y i • (e i - x (e i) • (1 : A)) := by
    have h0 : ∑ i ∈ (e.repr y).support, e.repr y i * x (e i) = 0 := by
      have := (RingHom.mem_ker).1 hy
      rw [← sum_repr_smul_eq e y, map_sum] at this
      simpa only [map_smul, smul_eq_mul] using this
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h0, zero_smul, sub_zero, sum_repr_smul_eq]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_⟩)
  · simp [RingHom.mem_ker]
  · exact (HasCoordsIn.basis8 i).sub2 (HasCoordsIn.smul (hx i) h₁)

private theorem IsSpannedByCoordsIn.mul (hm : ∀ i j, HasCoordsIn e K (e i * e j)) {I J : Ideal A}
    (hI : IsSpannedByCoordsIn e K I) (hIndexJ : IsSpannedByCoordsIn e K J) : IsSpannedByCoordsIn e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (hIndexJ b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, hvMem, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 hvMem.1, hu.2.mul hm hvMem.2⟩

private theorem IsSpannedByCoordsIn.pow (hm : ∀ i j, HasCoordsIn e K (e i * e j)) {I : Ideal A}
    (hI : IsSpannedByCoordsIn e K I) (n : ℕ) : IsSpannedByCoordsIn e K (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact coeffSpan_top
  | succ n ih => rw [pow_succ]; exact ih.mul hm hI

theorem ker_pow_mul_ker_pow_spanned (h₁ : HasCoordsIn e K 1) (hm : ∀ i j, HasCoordsIn e K (e i * e j))
    (x x' : A →ₐ[ℂ] ℂ) (hx : ∀ i, x (e i) ∈ K) (hx' : ∀ i, x' (e i) ∈ K) (m n : ℕ) :
    IsSpannedByCoordsIn e K (RingHom.ker x ^ m * RingHom.ker x' ^ n) :=
  ((ker_spanned_of_basis_values_mem h₁ x hx).pow hm m).mul hm ((ker_spanned_of_basis_values_mem h₁ x' hx').pow hm n)

def preimageScalars (I : Ideal A) : Subalgebra ℂ A := (⊥ : Subalgebra ℂ (A ⧸ I)).comap (Ideal.Quotient.mkₐ ℂ I)

theorem mem_scalar_mod_ideal_iff {I : Ideal A} {y : A} : y ∈ preimageScalars I ↔ ∃ β : ℂ, y - algebraMap ℂ A β ∈ I := by
  rw [preimageScalars, Subalgebra.mem_comap, Algebra.mem_bot]
  refine exists_congr fun β => ?_
  rw [← Ideal.Quotient.eq, eq_comm]
  rfl

theorem span_scalar_mod_ideal_eq (h₁ : HasCoordsIn e K 1) {I : Ideal A} (hI : IsSpannedByCoordsIn e K I) :
    Submodule.span ℂ {w | w ∈ preimageScalars I ∧ HasCoordsIn e K w} = Subalgebra.toSubmodule (preimageScalars I) := by
  refine le_antisymm (Submodule.span_le.2 fun w hw => hw.1) fun y hy => ?_
  obtain ⟨β, hβ⟩ := mem_scalar_mod_ideal_iff.1 hy
  rw [← sub_add_cancel y (algebraMap ℂ A β)]
  refine Submodule.add_mem _ (Submodule.span_mono (fun w hw => ?_) (hI _ hβ)) ?_
  · exact ⟨mem_scalar_mod_ideal_iff.2 ⟨0, by simpa using hw.1⟩, hw.2⟩
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(preimageScalars I).one_mem, h₁⟩)

theorem rank_quotient_scalar_mod_ideal {I : Ideal A} {δ : ℕ} (hI : Module.rank ℂ (A ⧸ I) = (δ + 1 : ℕ)) :
    Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (preimageScalars I)) = δ := by
  have : Nontrivial (A ⧸ I) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hI
    exact absurd hI.symm (by exact_mod_cast δ.succ_ne_zero)
  let N : Submodule ℂ (A ⧸ I) := Subalgebra.toSubmodule ⊥
  let f : A →ₗ[ℂ] (A ⧸ I) ⧸ N := N.mkQ ∘ₗ (Ideal.Quotient.mkₐ ℂ I).toLinearMap
  have hf : Function.Surjective f := N.mkQ_surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ I)
  have hToSubmoduleEq : Subalgebra.toSubmodule (preimageScalars I) = LinearMap.ker f := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rfl
  have hN := N.rank_quotient_add_rank
  rw [hI, Subalgebra.rank_toSubmodule, Subalgebra.rank_bot, Nat.cast_add_one] at hN
  rw [hToSubmoduleEq, (f.quotKerEquivOfSurjective hf).rank_eq]
  exact Cardinal.add_one_inj.1 hN

end ArithmeticCore.MilnorWood2.LaurentBasics
