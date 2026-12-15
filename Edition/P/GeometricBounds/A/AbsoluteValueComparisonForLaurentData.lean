/- Reading edition
Derives an implication between two conditions on a number field Laurent subalgebra using a
distinguished index and estimates involving absolute values.
-/

import P.GeometricBounds.F.FunctionFieldReductionChain

noncomputable section

open NumberField Module IntermediateField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Field
open Genus2 Genus2.LaurentFiltrations

theorem laurent_bound_of_absolute_values : FormsBoundImpliesVector := by
  intro F _ _ m A h H n η a b hp ⟨i₀, h₀⟩ hm hi hb
  have : Nonempty (Fin n) := ⟨i₀⟩
  have key : ∀ v : AbsoluteValue F ℝ, ∃ i, (η i).coeff 0 ≠ 0 ∧ ⨆ i, v ((η i).coeff 0) = v ((η i).coeff 0) := fun v => by
    obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v ((η i).coeff 0))
    exact ⟨i, v.pos_iff.1 ((v.pos h₀).trans_le (e ▸ Finite.le_ciSup (fun i => v ((η i).coeff 0)) i₀)), e.symm⟩
  choose i ne sup using key
  have smul : ∀ (c : F) j, IsPluriform2 m A (c • η j) := fun c j => ⟨fun k hk => by simp [(hp j).1 k hk], by
    rw [smul_eq_algebraMap_mul]; exact Submodule.smul_mem _ (algebraMap F A c) (hp j).2⟩
  have hf : {v : FinitePlace F | v ((η (i v.1)).coeff 0) ≠ 1}.Finite :=
    (Set.finite_iUnion fun j : {j // (η j).coeff 0 ≠ 0} => FinitePlace.hasFiniteMulSupport j.2).subset
      fun v hWitness => Set.mem_iUnion.2 ⟨⟨_, ne _⟩, hWitness⟩
  have hLogFinSupp : ∀ {f : FinitePlace F → ℝ}, {v | f v ≠ 1}.Finite → (fun v => Real.log (f v)).HasFiniteSupport :=
    fun hf => hf.subset fun v hWitness e => hWitness (by simp [e])
  have hInfPos : ∀ (v : InfinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  have hFinPos : ∀ (v : FinitePlace F) {x : F}, x ≠ 0 → 0 < v x := fun v _ => v.1.pos
  refine le_of_eq_of_le ?_ (H (fun v => (a v : F) • η (i v.1)) (fun v => (b v : F) • η (i v.1))
    (fun v => ⟨smul _ _, by simp [ne], fun σ e => e ▸ hm _ σ⟩) (fun v => ⟨smul _ _, by simp [ne], hi _ v⟩)
    ((hf.union hb).subset fun v hWitness => by by_contra e; simp_all))
  have e₁ : ∀ v : InfinitePlace F, ⨆ i, v ((η i).coeff 0) = v ((η (i v.1)).coeff 0) := fun v => sup v.1
  have e₂ : ∀ v : FinitePlace F, ⨆ i, v ((η i).coeff 0) = v ((η (i v.1)).coeff 0) := fun v => sup v.1
  rw [Height.logHeight_eq_log_mulHeight, mulHeight_eq (Function.ne_iff.2 ⟨i₀, h₀⟩)]
  simp only [e₁, e₂, HahnSeries.coeff_smul, smul_eq_mul, map_mul]
  rw [Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hInfPos v (ne _)) _).ne'
    (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => hFinPos v (ne _)).ne',
    Real.log_prod fun v _ => (pow_pos (hInfPos v (ne _)) _).ne', Real.log_finprod fun v => hFinPos v (ne _)]
  simp only [fun v => Real.log_mul (hInfPos v (a v).ne_zero).ne' (hInfPos v (ne v.1)).ne',
    fun v => Real.log_mul (hFinPos v (b v).ne_zero).ne' (hFinPos v (ne v.1)).ne', Real.log_pow, mul_add, Finset.sum_add_distrib]
  rw [finsum_add_distrib (hLogFinSupp hb) (hLogFinSupp hf)]
  ring

end ArithmeticCore.MilnorWood2.Field
