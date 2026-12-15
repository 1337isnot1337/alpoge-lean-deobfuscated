/- Reading edition
Transfers completeness along surjective distance-preserving homomorphisms, builds a strict
completed quotient, and extends a scaled distance-compatible map uniquely from a dense
image by taking limits.
-/

module

public import P.Auxiliary.S.SubobjectExtendedMetricTopology
public import P.Auxiliary.S.SubmoduleSystemPreorderQuotient

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_le_of_rel_zero {M : MeasuredSystem.{u} R} {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : M.rel A A' = 0)
    (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle M A A' B).trans (add_le_add le_rfl (rel_triangle M A' B' B))

def congr (M : MeasuredSystem.{u} R) : M.toSubmoduleModel.CompatibleOrder where
  le A B := M.rel A B = 0
  of_le := fun h => M.rel_eq_zero_of_le h
  trans {_ _ A B C} h h' := nonpos_iff_eq_zero.1
    ((rel_le_of_rel_zero (A := A) (A' := B) (B := C) h (M.rel_eq_zero_of_le le_rfl)).trans_eq h')
  inf C h := nonpos_iff_eq_zero.1 ((rel_inf_le M _ _ C).trans_eq h)
  sup C h := nonpos_iff_eq_zero.1 ((rel_sup_le M _ _ C).trans_eq h)
  map t _ _ h := nonpos_iff_eq_zero.1 ((rel_map_le M t _ _).trans_eq h)
  comap t _ _ h := nonpos_iff_eq_zero.1 ((rel_comap_le M t _ _).trans_eq h)

theorem isMeasuredSystem_of_surjective {M : MeasuredSystem.{u} R} {N : SubmoduleModel.{u} R} (φ : M.toSubmoduleModel.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : IsMeasuredSystem N r := by
  constructor
  · intro ι _ X Y hXY
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← inf_eq_left.2 hXY, ← InfHomClass.map_inf, hr]
    exact M.rel_eq_zero_of_le inf_le_right
  · intro ι _ X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
    rw [← InfHomClass.map_inf, hr, hr, M.rel_refl]
  · intro ι _ X Y Z hXY2 hYX
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := And.intro (hs ι X) (And.intro (hs ι Y) (hs ι Z))
    rw [← inf_eq_left.2 hYX, ← inf_eq_left.2 (le_inf hXY2 (hXY2.trans hYX))]
    rw [← InfHomClass.map_inf, ← InfHomClass.map_inf, hr, hr, hr]
    exact M.rel_add inf_le_right inf_le_right
  · intro ι κ _ _ t X Y
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs κ Y)
    rw [← SubmoduleModel.Hom.mapComm, ← SupHomClass.map_sup, ← SubmoduleModel.Hom.comapComm, hr, hr, M.rel_map]

private theorem exists_monotone_lift_of_surjective {α β F : Type*} [Lattice α] [Lattice β] [FunLike F α β]
    [SupHomClass F α β] {f : F} (hf : Function.Surjective f) {A : ℕ → β} (hA : Monotone A) :
    ∃ a : ℕ → α, Monotone a ∧ ∀ n, f (a n) = A n :=
  ⟨partialSups (Function.surjInv hf ∘ A), (partialSups _).monotone, fun n => by
    rw [← map_partialSups]; simpa [Function.surjInv_eq] using congrFun hA.partialSups_eq n⟩

theorem complete_of_surjective_rel_preserving {M N : MeasuredSystem.{u} R} (hM : M.Complete2) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.Complete2 := by
  constructor
  · intro ι _ A hA hb
    obtain ⟨a, ha, hEqApp⟩ := exists_monotone_lift_of_surjective (hs ι) hA
    obtain rfl := funext hEqApp
    obtain ⟨B, h₁, h₂⟩ := hM.up a ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩
  · intro ι _ A hA hb
    obtain ⟨a, ha, hEqApp⟩ := exists_monotone_lift_of_surjective (α := (M.toSubmoduleModel.Sub ι)ᵒᵈ)
      (β := (N.toSubmoduleModel.Sub ι)ᵒᵈ) (f := InfHom.dual ⟨φ.app ι, map_inf _⟩) (hs ι ·) hA.dual_right
    obtain rfl : A = fun n => φ.app ι (OrderDual.ofDual (a n)) := funext fun n => (hEqApp n).symm
    obtain ⟨B, h₁, h₂⟩ := hM.down (fun n => OrderDual.ofDual (a n)) ha (by simpa only [hr] using hb)
    exact ⟨φ.app ι B, fun n => by simpa only [hr] using h₁ n, by simpa only [hr] using h₂⟩

theorem exists_surjective_strict_of_complete (M : MeasuredSystem.{u} R) (h : M.Complete2) :
    ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hφ⟩ := SubmoduleModel.exists_quotient_realizing_order M.toSubmoduleModel (MeasuredSystem2.congr M)
  have key : ∀ {ι} [Fintype ι] {X Y : M.toSubmoduleModel.Sub ι}, φ.app ι X = φ.app ι Y → M.rel X Y = 0 :=
    fun e => (hφ _ _ _).1 e.le
  let r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞ := fun X Y =>
    M.rel (Function.surjInv (hs _) X) (Function.surjInv (hs _) Y)
  have hr (ι) [Fintype ι] (A B : M.toSubmoduleModel.Sub ι) : r (φ.app ι A) (φ.app ι B) = M.rel A B := by
    have e := Function.surjInv_eq (hs ι)
    exact le_antisymm (rel_le_of_rel_zero (key (e _)) (key (e _).symm))
      (rel_le_of_rel_zero (key (e _).symm) (key (e _)))
  let P : MeasuredSystem.{u} R := MeasuredSystem.of_dist_le2 N r (isMeasuredSystem_of_surjective φ hs hr)
  refine ⟨{ toMeasuredSystem := P, strict := ?_, complete := complete_of_surjective_rel_preserving (N := P) h φ hs hr },
    φ, hs, hr⟩
  intro ι _ X Y hXY
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (hs ι X) (hs ι Y)
  exact (hφ ι a b).2 ((hr ι a b).symm.trans hXY)

section Extend
variable {M : SubmoduleModel.{u} R} {N : MeasuredSystem.{u} R} {P : StrictMeasuredSystem.{u} R} {φ : M.Hom N.toSubmoduleModel} {ψ : M.Hom P.toSubmoduleModel}
  {c : ℝ≥0}

theorem exists_tendsto_app_of_dense (hφ : ∀ B : N.toSubmoduleModel.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (B : N.toSubmoduleModel.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  choose A hA using fun n : ℕ => hφ B (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  exact ⟨A, tendsto_iff_edist_tendsto_0.2 <|
    tendsto_nhds_bot_mono' ENNReal.tendsto_inv_nat_nhds_zero fun n => (hA n).le⟩

theorem tendsto_nnreal_mul_ennreal {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0)
    (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) :=
  ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)

private theorem edist_app_eq_mul_edist
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    (A B : M.Sub ι) : edist (ψ.app ι A) (ψ.app ι B) = c * edist (φ.app ι A) (φ.app ι B) := by
  rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, h, h, mul_add]

theorem exists_common_limit_of_rel_scaled
    (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubmoduleModel.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubmoduleModel.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, hA₀⟩ := hB
  obtain ⟨b, hb, hb₀⟩ := EMetric.cauchySeq_iff_le_tendsto_0.1 hA₀.cauchySeq
  have hc : CauchySeq fun n => ψ.app ι (A₀ n) := EMetric.cauchySeq_iff_le_tendsto_0.2
    ⟨fun k => (c : ℝ≥0∞) * b k, fun n m k hn hm =>
      (edist_app_eq_mul_edist h _ _).trans_le (mul_le_mul_right (hb n m k hn hm) _),
      by simpa using MeasuredSystem2.tendsto_nnreal_mul_ennreal c hb₀⟩
  obtain ⟨C, hC⟩ := exists_limit_of_cauchy P.complete hc
  refine ⟨C, fun A hA => ?_⟩
  have h₁ := (MeasuredSystem2.tendsto_nnreal_mul_ennreal c (hA.edist hA₀)).add (tendsto_iff_edist_tendsto_0.1 hC)
  rw [edist_self, mul_zero, zero_add] at h₁
  refine tendsto_iff_edist_tendsto_0.2 (tendsto_nhds_bot_mono' h₁ fun n => ?_)
  rw [← edist_app_eq_mul_edist h]
  exact edist_triangle _ _ _

theorem reduction_baseChange
    (hφ : ∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleModel.Hom P.toSubmoduleModel, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  choose a ha using fun ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι) => exists_tendsto_app_of_dense (hφ ι) B
  choose F hF using fun ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι) => exists_common_limit_of_rel_scaled (h ι) ⟨_, ha ι B⟩
  have F_eq_of_admissible2 (ι) [Fintype ι] (A : M.Sub ι) : F ι (φ.app ι A) = ψ.app ι A :=
    tendsto_unique_of_strict (hF ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubmoduleModel.Hom P.toSubmoduleModel :=
    { app := fun ι _ =>
        { toFun := F ι
          map_sup' := fun X Y => tendsto_unique_of_strict (hF ι _ (fun n => a ι X n ⊔ a ι Y n)
            (by simpa only [SupHomClass.map_sup] using tendsto_sup (ha ι X) (ha ι Y)))
            (by simpa only [SupHomClass.map_sup] using
              tendsto_sup (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_inf' := fun X Y => tendsto_unique_of_strict (hF ι _ (fun n => a ι X n ⊓ a ι Y n)
            (by simpa only [InfHomClass.map_inf] using tendsto_val_inf_apply (ha ι X) (ha ι Y)))
            (by simpa only [InfHomClass.map_inf] using
              tendsto_val_inf_apply (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y)))
          map_top' := by simpa using F_eq_of_admissible2 ι ⊤
          map_bot' := by simpa using F_eq_of_admissible2 ι ⊥ }
      mapComm := fun t X => tendsto_unique_of_strict (hF _ _ (fun n => (a _ X n).map t)
        (by simpa only [SubmoduleModel.Hom.mapComm] using tendsto_map2 t (ha _ X)))
        (by simp only [SubmoduleModel.Hom.mapComm]; exact tendsto_map2 t (hF _ _ _ (ha _ X)))
      comapComm := fun t Y => tendsto_unique_of_strict (hF _ _ (fun n => (a _ Y n).comap2 t)
        (by simpa only [SubmoduleModel.Hom.comapComm] using tendsto_comap2 t (ha _ Y)))
        (by simp only [SubmoduleModel.Hom.comapComm]; exact tendsto_comap2 t (hF _ _ _ (ha _ Y))) }
  refine ⟨χ, ⟨F_eq_of_admissible2, fun ι _ X Y => tendsto_nhds_unique
    (tendsto_rel (hF ι _ _ (ha ι X)) (hF ι _ _ (ha ι Y))) ?_⟩, ?_⟩
  · simpa only [h] using MeasuredSystem2.tendsto_nnreal_mul_ennreal c (tendsto_rel (ha ι X) (ha ι Y))
  rintro χ' ⟨hχ, hChiSpec⟩
  refine SubmoduleModel.Hom.ext fun ι _ X => tendsto_unique_of_strict ?_ (hF ι _ _ (ha ι X))
  have hL : LipschitzWith c (χ'.app ι) := fun A B => by rw [edist_eq_rel_add_rel, edist_eq_rel_add_rel, hChiSpec, hChiSpec, mul_add]
  simpa only [Function.comp_def, hχ] using (hL.continuous.tendsto X).comp (ha ι X)
end Extend

end AuxiliaryTheory.MeasuredSystem2
