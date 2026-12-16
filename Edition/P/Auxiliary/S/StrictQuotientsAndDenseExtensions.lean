/- Reading edition
Forms strict quotients of complete measured systems. For dense φ, if rel on ψ-images in a strict
system equals c times rel on φ-images, c ≥ 0 real, ψ factors uniquely through φ at scale c.
-/

module

public import P.Auxiliary.M.MeasuredSubmoduleMetricCompleteness
public import P.Auxiliary.S.SubmoduleSystemOrderQuotient

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]

def congr (M : MeasuredSystem.{u} R) : M.toSubmoduleModel.CompatibleOrder where
  le A B := M.rel A B = 0
  of_le := M.rel_eq_zero_of_le
  trans {_ _ A B C} h h' := le_zero_iff.1 ((rel_triangle M A B C).trans (by rw [h, h', add_zero]))
  inf C h := le_zero_iff.1 ((rel_inf_le M _ _ C).trans h.le)
  sup C h := le_zero_iff.1 ((rel_sup_le M _ _ C).trans h.le)
  map t _ _ h := le_zero_iff.1 ((rel_map_le M t _ _).trans h.le)
  comap t _ _ h := le_zero_iff.1 ((rel_comap_le M t _ _).trans h.le)

theorem rel_le_of_rel_zero {M : MeasuredSystem.{u} R} {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : M.rel A A' = 0) (hB : M.rel B' B = 0) :
    M.rel A B ≤ M.rel A' B' := by
  simpa [hA, hB] using (rel_triangle M A A' B).trans (add_le_add le_rfl (rel_triangle M A' B' B))

theorem isMeasuredSystem_of_surjective {M : MeasuredSystem.{u} R} {N : SubmoduleModel.{u} R} (φ : M.toSubmoduleModel.Hom N)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    {r : ∀ {ι : Type} [Fintype ι], N.Sub ι → N.Sub ι → ℝ≥0∞}
    (hr : ∀ ι [Fintype ι] A B, r (φ.app ι A) (φ.app ι B) = M.rel A B) : IsMeasuredSystem N r where
  rel_eq_zero_of_le {ι _ X Y} h := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← inf_eq_left.2 h, ← φ.app_inf, hr, M.rel_eq_zero_of_le inf_le_right]
  rel_inf_right {ι _} X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    rw [← φ.app_inf, hr, hr, M.rel_inf_right]
  rel_add {ι _ X Y Z} h h' := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs ι Y
    obtain ⟨C, rfl⟩ := hs ι Z
    rw [← inf_eq_right.2 h, ← inf_eq_right.2 h', ← φ.app_inf, ← φ.app_inf, hr, hr, hr,
      M.rel_add inf_le_left inf_le_left]
  rel_map {ι κ _ _} t X Y := by
    obtain ⟨A, rfl⟩ := hs ι X
    obtain ⟨B, rfl⟩ := hs κ Y
    rw [← φ.mapComm, ← φ.app_sup, ← φ.comapComm, hr, hr, M.rel_map]

theorem complete_of_surjective_rel_preserving {M N : MeasuredSystem.{u} R} (hM : M.Complete2) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι))
    (hr : ∀ ι [Fintype ι] A B, N.rel (φ.app ι A) (φ.app ι B) = M.rel A B) : N.Complete2 :=
  complete_of_cauchy_converges fun ι _ X hX => by
    choose A hA using fun n => hs ι (X n)
    obtain ⟨B, hB⟩ := exists_limit_of_cauchy hM (A := A) (by simpa only [cauchySeq_iff_rel_le, ← hA, hr] using hX)
    exact ⟨φ.app ι B, by simpa only [tendsto_iff_rel_add_rel, ← hA, hr] using hB⟩

theorem exists_surjective_strict_of_complete (M : MeasuredSystem.{u} R) (h : M.Complete2) : ∃ (N : StrictMeasuredSystem.{u} R) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := by
  obtain ⟨N, φ, hs, hle⟩ := M.toSubmoduleModel.exists_quotient_realizing_order (congr M)
  choose σ hσ using hs
  have hr : ∀ ι [Fintype ι] (A B : M.toSubmoduleModel.Sub ι), M.rel (σ ι (φ.app ι A)) (σ ι (φ.app ι B)) = M.rel A B :=
    fun ι _ A B => le_antisymm (rel_le_of_rel_zero ((hle ι _ _).1 (hσ ι _).le) ((hle ι _ _).1 (hσ ι _).ge))
      (rel_le_of_rel_zero ((hle ι _ _).1 (hσ ι _).ge) ((hle ι _ _).1 (hσ ι _).le))
  have hs : ∀ ι [Fintype ι], Function.Surjective (φ.app ι) := fun ι _ X => ⟨_, hσ ι X⟩
  let P : MeasuredSystem.{u} R := .ofIsMeasuredSystem N (fun {ι} _ X Y => M.rel (σ ι X) (σ ι Y)) (isMeasuredSystem_of_surjective φ hs hr)
  refine ⟨⟨P, fun {ι _ X Y} h₀ => ?_, complete_of_surjective_rel_preserving (N := P) h φ hs hr⟩, φ, hs, hr⟩
  rw [← hσ ι X, ← hσ ι Y]
  exact (hle ι _ _).2 h₀

section Extend
variable {M : SubmoduleModel.{u} R} {N : MeasuredSystem.{u} R} {P : StrictMeasuredSystem.{u} R} {φ : M.Hom N.toSubmoduleModel} {ψ : M.Hom P.toSubmoduleModel} {c : ℝ≥0}

theorem exists_tendsto_app_of_dense (hφ : ∀ B : N.toSubmoduleModel.Sub ι, ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε) (B : N.toSubmoduleModel.Sub ι) :
    ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) := by
  have h : B ∈ closure (Set.range (φ.app ι)) := EMetric.mem_closure_iff.2 fun ε hε =>
    (hφ B ε hε).elim fun A hA => ⟨_, ⟨A, rfl⟩, by rwa [edist_comm]⟩
  obtain ⟨X, hX, lim⟩ := mem_closure_iff_seq_limit.1 h
  choose A hA using hX
  exact ⟨A, by simpa only [hA] using lim⟩

theorem tendsto_nnreal_mul_ennreal {α : Type*} {l : Filter α} {a : α → ℝ≥0∞} {b : ℝ≥0∞} (c : ℝ≥0) (h : Tendsto a l (𝓝 b)) :
    Tendsto (fun x => c * a x) l (𝓝 (c * b)) := ENNReal.Tendsto.const_mul h (.inr ENNReal.coe_ne_top)

theorem exists_common_limit_of_rel_scaled (h : ∀ A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B))
    {B : N.toSubmoduleModel.Sub ι} (hB : ∃ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B)) :
    ∃ C : P.toSubmoduleModel.Sub ι, ∀ A : ℕ → M.Sub ι, Tendsto (fun n => φ.app ι (A n)) atTop (𝓝 B) →
      Tendsto (fun n => ψ.app ι (A n)) atTop (𝓝 C) := by
  obtain ⟨A₀, h₀⟩ := hB
  have hCauchyApprox : CauchySeq fun n => ψ.app ι (A₀ n) := cauchySeq_iff_rel_le.2 fun ε hε => by
    have lim := tendsto_nnreal_mul_ennreal c (tendsto_rel (h₀.comp tendsto_fst) (h₀.comp (tendsto_snd (f := atTop))))
    rw [rel_self, mul_zero, prod_atTop_atTop_eq] at lim
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ENNReal.tendsto_nhds_zero.1 lim ε hε)
    exact ⟨max k.1 k.2, fun m hm n hn => (h _ _).trans_le (hk (m, n) ⟨le_of_max_le_left hm, le_of_max_le_right hn⟩)⟩
  obtain ⟨C, hC⟩ := exists_limit_of_cauchy P.complete hCauchyApprox
  refine ⟨C, fun A hA => tendsto_iff_rel_add_rel.2 ?_⟩
  have hEdistTendstoZero : Tendsto (fun n => edist (ψ.app ι (A n)) (ψ.app ι (A₀ n))) atTop (𝓝 0) := by
    simpa only [edist_self, edist_eq_rel_add_rel, h, ← mul_add, rel_self, add_zero, mul_zero] using tendsto_nnreal_mul_ennreal c (hA.edist h₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa [edist_eq_rel_add_rel] using hEdistTendstoZero.add (tendsto_iff_rel_add_rel.1 hC)) (fun _ => zero_le)
    fun n => edist_triangle (ψ.app ι (A n)) (ψ.app ι (A₀ n)) C

theorem existsUnique_extend_of_dense (hφ : ∀ ι [Fintype ι] (B : N.toSubmoduleModel.Sub ι), ∀ ε > 0, ∃ A, edist (φ.app ι A) B < ε)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toSubmoduleModel.Hom P.toSubmoduleModel, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := by
  have seq := fun ι [Fintype ι] => exists_tendsto_app_of_dense (hφ ι)
  choose f hf using fun ι [Fintype ι] B => exists_common_limit_of_rel_scaled (h ι) (seq ι B)
  have ext : ∀ ι [Fintype ι] A, f ι (φ.app ι A) = ψ.app ι A := fun ι _ A =>
    tendsto_unique_of_strict (hf ι _ (fun _ => A) tendsto_const_nhds) tendsto_const_nhds
  let χ : N.toSubmoduleModel.Hom P.toSubmoduleModel :=
    { app ι _ :=
        { toFun := f ι
          map_sup' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine tendsto_unique_of_strict (hf ι _ (fun n => A n ⊔ B n) (by simpa using tendsto_sup hA hB)) ?_
            simpa using tendsto_sup (hf ι X A hA) (hf ι Y B hB)
          map_inf' X Y := by
            obtain ⟨A, hA⟩ := seq ι X
            obtain ⟨B, hB⟩ := seq ι Y
            refine tendsto_unique_of_strict (hf ι _ (fun n => A n ⊓ B n) (by simpa using tendsto_sub_inf hA hB)) ?_
            simpa using tendsto_sub_inf (hf ι X A hA) (hf ι Y B hB)
          map_top' := by simpa using ext ι ⊤
          map_bot' := by simpa using ext ι ⊥ }
      mapComm {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq ι X
        refine tendsto_unique_of_strict (hf κ _ (fun n => (A n).map t) (by simpa only [φ.mapComm] using tendsto_map2 t hA)) ?_
        simp only [ψ.mapComm]
        exact tendsto_map2 t (hf ι X A hA)
      comapComm {ι κ _ _} t X := by
        obtain ⟨A, hA⟩ := seq κ X
        refine tendsto_unique_of_strict (hf ι _ (fun n => (A n).comap2 t)
          (by simpa only [φ.comapComm] using tendsto_comap2 t hA)) ?_
        simp only [ψ.comapComm]
        exact tendsto_comap2 t (hf κ X A hA) }
  refine ⟨χ, ⟨ext, fun ι _ X Y => ?_⟩, fun χ' ⟨ext', scale⟩ => SubmoduleModel.Hom.ext fun ι _ X => ?_⟩
  · obtain ⟨A, hA⟩ := seq ι X
    obtain ⟨B, hB⟩ := seq ι Y
    refine tendsto_nhds_unique (tendsto_rel (hf ι X A hA) (hf ι Y B hB)) ?_
    simpa only [h] using tendsto_nnreal_mul_ennreal c (tendsto_rel hA hB)
  · obtain ⟨A, hA⟩ := seq ι X
    refine tendsto_unique_of_strict ?_ (hf ι X A hA)
    simpa only [tendsto_iff_rel_add_rel, ← ext', scale, ← mul_add, mul_zero] using tendsto_nnreal_mul_ennreal c (tendsto_iff_rel_add_rel.1 hA)
end Extend

end AuxiliaryTheory.MeasuredSystem2
