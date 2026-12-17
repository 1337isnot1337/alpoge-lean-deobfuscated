/- Reading edition
An explicit equivalence swaps `ZMod q₁ × ZMod q₂` with `ZMod q₂ × ZMod q₁` when `q₁ ≤ q₂`. It
is the identity on representatives below `q₁` and swaps the coordinates otherwise. Coupling
constructions in both directions use auxiliary randomness. Each preserves `Uniform2` jointly
with an arbitrary side variable. The probability that some coordinate value changes is at most
`Fintype.card D * ((q₂ : ℝ) - q₁) / q₂`.

Warnings: `nondegenerate_fst_equiv_map` preserves `Uniform2` uniformity of the first
component. It states no nondegeneracy hypothesis. `hXGNondeg` binds the joint `Uniform2`
hypothesis in both coupling constructions.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ModulusChange
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.RealizationSystem

variable {D : Type} [Fintype D] [DecidableEq D]

def zmodSwapEquiv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) : ZMod q₁ × ZMod q₂ ≃ ZMod q₂ × ZMod q₁ where
  toFun p := if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1)
  invFun p := if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1)
  left_inv := by
    rintro ⟨a, u⟩
    by_cases hu : u.val < q₁
    · have ha : ((a.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)]; exact a.val_lt
      simp only [hu, if_true]
      rw [if_pos ha]
      refine Prod.ext ?_ ?_
      · show (((a.val : ZMod q₂)).val : ZMod q₁) = a
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h), ZMod.natCast_zmod_val]
      · show (((u.val : ZMod q₁)).val : ZMod q₂) = u
        rw [ZMod.val_cast_of_lt hu, ZMod.natCast_zmod_val]
    · simp only [hu, if_false]
  right_inv := by
    rintro ⟨c, b⟩
    by_cases hc : c.val < q₁
    · have hb : ((b.val : ZMod q₂)).val < q₁ := by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h)]; exact b.val_lt
      simp only [hc, if_true]
      rw [if_pos hb]
      refine Prod.ext ?_ ?_
      · show (((c.val : ZMod q₁)).val : ZMod q₂) = c
        rw [ZMod.val_cast_of_lt hc, ZMod.natCast_zmod_val]
      · show (((b.val : ZMod q₂)).val : ZMod q₁) = b
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le b.val_lt h), ZMod.natCast_zmod_val]
    · simp only [hc, if_false]

theorem zmodSwapEquiv_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₁ × ZMod q₂) :
    zmodSwapEquiv h p = if p.2.val < q₁ then ((p.1.val : ZMod q₂), (p.2.val : ZMod q₁)) else (p.2, p.1) := rfl

theorem zmodSwapEquiv_symm_apply {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (p : ZMod q₂ × ZMod q₁) :
    (zmodSwapEquiv h).symm p = if p.1.val < q₁ then ((p.1.val : ZMod q₁), (p.2.val : ZMod q₂)) else (p.2, p.1) := rfl

theorem zmodSwapEquiv_fst_val {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (a : ZMod q₁) (u : ZMod q₂)
    (hu : u.val < q₁) : (zmodSwapEquiv h (a, u)).1.val = a.val := by
  rw [zmodSwapEquiv_apply, if_pos hu]
  exact ZMod.val_cast_of_lt (lt_of_lt_of_le a.val_lt h)

theorem zmodSwapEquiv_symm_fst_val {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) (x : ZMod q₂) (u : ZMod q₁)
    (hx : x.val < q₁) : ((zmodSwapEquiv h).symm (x, u)).1.val = x.val := by
  rw [zmodSwapEquiv_symm_apply, if_pos hx]
  exact ZMod.val_cast_of_lt hx

def piProdEquiv {α β γ δ : Type} (σ : α × β ≃ γ × δ) : (D → α) × (D → β) ≃ (D → γ) × (D → δ) where
  toFun p := (fun j => (σ (p.1 j, p.2 j)).1, fun j => (σ (p.1 j, p.2 j)).2)
  invFun p := (fun j => (σ.symm (p.1 j, p.2 j)).1, fun j => (σ.symm (p.1 j, p.2 j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp
  right_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> simp

def splitPowerCoordinates {α β γ δ Γ : Type} (σ : α × β ≃ γ × δ) :
    ((D → α) × (D → β)) × Γ ≃ ((D → γ) × Γ) × (D → δ) where
  toFun z := (((piProdEquiv σ z.1).1, z.2), (piProdEquiv σ z.1).2)
  invFun y := ((piProdEquiv σ).symm (y.1.1, y.2), y.1.2)
  left_inv z := by simp
  right_inv y := by simp

theorem nondegenerate_fst_equiv_map {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (σ : α × β ≃ γ × δ)
    (X : SampleDomain → D → α) (W : SampleDomain → D → β) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ) (h : Uniform2 (pair2 (pair2 X W) V)) :
    Uniform2 (pair2 (fun o j => (σ (X o j, W o j)).1) V) := by
  have h1 := Locality.nondegenerate_comp_equiv h (splitPowerCoordinates (D := D) (Γ := Γ) σ)
  exact Locality.nondegenerate_fst_of_pair (E := fun o => (splitPowerCoordinates (D := D) (Γ := Γ) σ (pair2 (pair2 X W) V o)).1)
    (E' := fun o => (splitPowerCoordinates (D := D) (Γ := Γ) σ (pair2 (pair2 X W) V o)).2) h1

theorem prob_mono9 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem prob_exists_finset_le_sum (A : D → SampleDomain → Prop) : prob (fun o => ∃ j, A j o) ≤ ∑ j, prob (A j) := by
  have hs : {ω | ∃ j, A j ω} = ⋃ j, {ω | A j ω} := by ext; simp
  unfold prob
  rw [hs]
  exact measureReal_iUnion_fintype_le _

theorem prob_val_not_lt_le {q₁ q₂ : ℕ} [NeZero q₂] (h : q₁ ≤ q₂) {E : SampleDomain → ZMod q₂} (hE : Uniform2 E) :
    prob (fun o => ¬ (E o).val < q₁) ≤ ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Locality.prob_uniform_pred hE (fun u => ¬ u.val < q₁)]
  unfold FiniteEntropy.prob
  rw [ZMod.card]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h]
  have key : ∀ s : Finset (ZMod q₂), (∀ u ∈ s, ¬ u.val < q₁) → s.card ≤ q₂ - q₁ := by
    intro s hs
    calc s.card = (s.image ZMod.val).card := (Finset.card_image_of_injective _ (ZMod.val_injective q₂)).symm
      _ ≤ (Finset.Ico q₁ q₂).card := by
          refine Finset.card_le_card fun n hn => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
          exact Finset.mem_Ico.mpr ⟨not_lt.mp (hs a ha), a.val_lt⟩
      _ = q₂ - q₁ := Nat.card_Ico _ _
  exact Nat.cast_le.mpr (key _ fun u hu => by simp only [Finset.mem_filter] at hu; exact hu.2)

theorem scaled_sum_estimate {q₁ q₂ : ℕ} : ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ = Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem exists_modulus_increase_coupling {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : ResidueVector D q₁ → Θ → ResidueVector D q₂),
      ∀ (X : SampleDomain → ResidueVector D q₁) (W : SampleDomain → Θ) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ), Uniform2 (pair2 (pair2 X W) V) →
        Uniform2 (pair2 (fun o => f (X o) (W o)) V) ∧
          prob (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₂, inferInstance, inferInstance, fun x w j => (zmodSwapEquiv h (x j, w j)).1, ?_⟩
  intro X W Γ _ V hXGNondeg
  refine ⟨nondegenerate_fst_equiv_map (zmodSwapEquiv h) X W V hXGNondeg, ?_⟩
  have hW : Uniform2 W := Locality.nondegenerate_snd_of_pair (Locality.nondegenerate_fst_of_pair hXGNondeg)
  have hWUniform : ∀ j, Uniform2 fun o => W o j := fun j => ((nondegenerate_family_iff (E := fun j o => W o j)).mp hW).1 j
  calc _ ≤ prob (fun o => ∃ j, ¬ (W o j).val < q₁) :=
        prob_mono9 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (zmodSwapEquiv_fst_val h _ _ hlt)⟩
    _ ≤ ∑ j, prob (fun o => ¬ (W o j).val < q₁) := prob_exists_finset_le_sum _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => prob_val_not_lt_le h (hWUniform j)
    _ = _ := scaled_sum_estimate

theorem exists_modulus_decrease_coupling {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h : q₁ ≤ q₂) :
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : ResidueVector D q₂ → Θ → ResidueVector D q₁),
      ∀ (X : SampleDomain → ResidueVector D q₂) (W : SampleDomain → Θ) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ), Uniform2 (pair2 (pair2 X W) V) →
        Uniform2 (pair2 (fun o => f (X o) (W o)) V) ∧
          prob (fun o => ∃ j, (f (X o) (W o) j).val ≠ (X o j).val) ≤ Fintype.card D * ((q₂ : ℝ) - q₁) / q₂ := by
  refine ⟨D → ZMod q₁, inferInstance, inferInstance, fun x w j => ((zmodSwapEquiv h).symm (x j, w j)).1, ?_⟩
  intro X W Γ _ V hXGNondeg
  refine ⟨nondegenerate_fst_equiv_map (zmodSwapEquiv h).symm X W V hXGNondeg, ?_⟩
  have hX : Uniform2 X := Locality.nondegenerate_fst_of_pair (Locality.nondegenerate_fst_of_pair hXGNondeg)
  have hXUniform : ∀ j, Uniform2 fun o => X o j := fun j => ((nondegenerate_family_iff (E := fun j o => X o j)).mp hX).1 j
  calc _ ≤ prob (fun o => ∃ j, ¬ (X o j).val < q₁) :=
        prob_mono9 fun o ⟨j, hj⟩ => ⟨j, fun hlt => hj (zmodSwapEquiv_symm_fst_val h _ _ hlt)⟩
    _ ≤ ∑ j, prob (fun o => ¬ (X o j).val < q₁) := prob_exists_finset_le_sum _
    _ ≤ ∑ _j : D, ((q₂ : ℝ) - q₁) / q₂ := Finset.sum_le_sum fun j _ => prob_val_not_lt_le h (hXUniform j)
    _ = _ := scaled_sum_estimate

end ZetaTheory.RealizationSystem.ModulusChange

end
