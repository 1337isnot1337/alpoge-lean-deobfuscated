/- Reading edition
Defines split matrix data with a one sided inverse and kernel column, and shows comaps
under such splits preserve relative measures and control dimension.
-/

module
public import P.Analytic.L.LibraryRootAggregator

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Sieve
universe u

section GroupAction2
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ : Type}

theorem arithmeticAction_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : act2 W t x k = ∑ i, t k i • x i := rfl

theorem arithmeticAction_mul_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act2 W (s * t) x = act2 W s (act2 W t x) := AuxiliaryTheory.arithmeticAction_mul_apply s t x

theorem arithmeticAction_one_apply [Fintype ι] [DecidableEq ι] (x : ι → W) : act2 W (1 : Matrix ι ι R) x = x := AuxiliaryTheory.arithmeticAction_one_apply x

theorem arithmeticAction_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : act2 W (s + t) x = act2 W s x + act2 W t x := AuxiliaryTheory.arithmeticAction_add_apply s t x

theorem arithmeticAction_zero_apply [Fintype ι] (x : ι → W) : act2 W (0 : Matrix κ ι R) x = 0 := AuxiliaryTheory.arithmeticAction_zero_apply x

end GroupAction2

def columnMatrix2 {R ι : Type} (v : ι → R) : Matrix ι Unit R := fun i _ => v i

theorem mul_colMatrix {R ι κ : Type} [CommRing R] [Fintype ι] (t : Matrix κ ι R) (v : ι → R) :
    t * columnMatrix2 v = columnMatrix2 (t.mulVec v) := by ext i j; simp [columnMatrix2, Matrix.mul_apply, Matrix.mulVec, dotProduct]

section Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem mem_sup2 {A B : M.Sub ι} {x : ι → M.W} : x ∈ (A ⊔ B).1 ↔ ∃ y ∈ A.1, ∃ z ∈ B.1, y + z = x := Submodule.mem_sup
theorem mem_comap2 {t : Matrix κ ι R} {B : M.Sub κ} {x : ι → M.W} :
    x ∈ (B.comap2 t).1 ↔ act2 M.W t x ∈ B.1 := Iff.rfl
theorem mem_step_iff_fixed {U : M.Sub Unit} {x : ι → M.W} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ => x i) ∈ U.1 := SubmoduleModel.Sub.mem_step_iff_fixed

theorem top_pow2 : (⊤ : M.Sub Unit).pow ι = ⊤ := SubmoduleModel.Sub.pow_top

theorem map_map2 (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) := SubmoduleModel.Sub.map_map2 s t A

theorem map_one2 [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := SubmoduleModel.Sub.map_one2 A

theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap2 (1 : Matrix ι ι R) = A := SubmoduleModel.Sub.comap_one A

theorem comap_top2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap2 t = ⊤ := SubmoduleModel.Sub.comap_top2 t

theorem action_mem_pow {U : M.Sub Unit} (t : Matrix κ ι R) {x : ι → M.W} (hx : x ∈ (U.pow ι).1) :
    act2 M.W t x ∈ (U.pow κ).1 := by
  rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
  intro k
  have e : (fun _ : Unit => act2 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by funext u; simp [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)

theorem mem_pow_unit {U : M.Sub Unit} {x : Unit → M.W} : x ∈ (U.pow Unit).1 ↔ x ∈ U.1 := by rw [SubmoduleModel.Sub.mem_step_iff_fixed]; exact ⟨fun hx => hx (), fun hx _ => hx⟩

theorem colMatrix_action_mem_pow {U : M.Sub Unit} (v : ι → R) {x : Unit → M.W} (hx : x ∈ U.1) :
    act2 M.W (columnMatrix2 v) x ∈ (U.pow ι).1 := action_mem_pow (columnMatrix2 v) (mem_pow_unit.2 hx)

end Sub

structure Split2 {R ι κ : Type} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (s : Matrix κ ι R) (r : Matrix ι κ R) (c : ι → R) (d : Matrix Unit ι R) : Prop where
  mulRightEqOne : s * r = 1
  mulColEqZero : s * columnMatrix2 c = 0
  uniform_zilber_pink_of_reduction : r * s + columnMatrix2 c * d = 1

namespace Split2
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem map5 {R' : Type} [CommRing R'] (f : R →+* R') (h : Split2 s r c d) :
    Split2 (s.map f) (r.map f) (fun i => f (c i)) (d.map f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h.mulRightEqOne, Matrix.map_one _ f.map_zero f.map_one]
  · change s.map f * (columnMatrix2 c).map f = 0
    rw [← Matrix.map_mul, h.mulColEqZero, Matrix.map_zero _ f.map_zero]
  · change r.map f * s.map f + (columnMatrix2 c).map f * d.map f = 1
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ f.map_add, h.uniform_zilber_pink_of_reduction,
      Matrix.map_one _ f.map_zero f.map_one]

theorem action_section_cancel (h : Split2 s r c d) (y : κ → M.W) : act2 M.W s (act2 M.W r y) = y := by rw [← AuxiliaryTheory.arithmeticAction_mul_apply, h.mulRightEqOne, AuxiliaryTheory.arithmeticAction_one_apply]

theorem action_kernel_vector_zero (h : Split2 s r c d) (z : Unit → M.W) : act2 M.W s (act2 M.W (columnMatrix2 c) z) = 0 := by rw [← AuxiliaryTheory.arithmeticAction_mul_apply, h.mulColEqZero, AuxiliaryTheory.arithmeticAction_zero_apply]

theorem reconstruct_of_action_zero (h : Split2 s r c d) {x : ι → M.W} (hx : act2 M.W s x = 0) :
    act2 M.W (columnMatrix2 c) (act2 M.W d x) = x := by
  have e := congrArg (fun t : Matrix ι ι R => act2 M.W t x) h.uniform_zilber_pink_of_reduction
  simpa only [AuxiliaryTheory.arithmeticAction_add_apply, AuxiliaryTheory.arithmeticAction_mul_apply, AuxiliaryTheory.arithmeticAction_one_apply, hx, map_zero, zero_add] using e

variable (U : M.Sub Unit)

theorem map_comap_eq2 (h : Split2 s r c d) {Y : M.Sub κ} (hY : Y ≤ U.pow κ) : (U.pow ι ⊓ Y.comap2 s).map s = Y := by
  rw [SubmoduleModel.Sub.map_inf_comap]
  exact inf_eq_right.2 fun y hy => ⟨act2 M.W r y, action_mem_pow r (hY hy), h.action_section_cancel y⟩

theorem pow_inf_comap_sup_vector (h : Split2 s r c d) (B : M.Sub κ) (u : κ → R) :
    U.pow ι ⊓ (B ⊔ U.mapVector u).comap2 s = (U.pow ι ⊓ B.comap2 s) ⊔ U.mapVector (r.mulVec u) := by
  have hSmulFamilyEq : ∀ (v : ι → R) (w : M.W), (fun i => v i • w) = act2 M.W (columnMatrix2 v) (fun _ : Unit => w) := by intro v w; funext i; simp [AuxiliaryTheory.arithmeticAction_apply, columnMatrix2]
  have hs : ∀ w : M.W, act2 M.W s (fun i => r.mulVec u i • w) = fun k => u k • w := by
    intro w
    have hu : (fun k => u k • w) = act2 M.W (columnMatrix2 u) (fun _ : Unit => w) := by funext k; simp [AuxiliaryTheory.arithmeticAction_apply, columnMatrix2]
    rw [hSmulFamilyEq (r.mulVec u) w, hu, ← AuxiliaryTheory.arithmeticAction_mul_apply, mul_colMatrix, Matrix.mulVec_mulVec, h.mulRightEqOne, Matrix.one_mulVec]
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((B ⊔ U.mapVector u).comap2 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨b, hb, z, hz, hbz⟩ := Submodule.mem_sup.1 (SubmoduleModel.Sub.mem_comap2.1 hxs)
    obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hz
    have hcol : (fun i => r.mulVec u i • w) ∈ (U.pow ι).1 := by
      rw [hSmulFamilyEq]
      exact colMatrix_action_mem_pow _ hw
    refine Submodule.mem_sup.2 ⟨x - fun i => r.mulVec u i • w, ?_, _, SubmoduleModel.Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩, sub_add_cancel _ _⟩
    refine Submodule.mem_inf.2 ⟨sub_mem hxU hcol, ?_⟩
    show act2 M.W s (x - fun i => r.mulVec u i • w) ∈ B.1
    rw [map_sub, hs, ← hbz, add_sub_cancel_right]
    exact hb
  · refine sup_le (inf_le_inf_left _ (SubmoduleModel.Sub.comap_mono2 s le_sup_left)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_vectorImage.1 hx
    refine Submodule.mem_inf.2 ⟨?_, ?_⟩
    · rw [hSmulFamilyEq]
      exact colMatrix_action_mem_pow _ hw
    · show act2 M.W s (fun i => r.mulVec u i • w) ∈ (B ⊔ U.mapVector u).1
      rw [hs]
      exact Submodule.mem_sup_right (SubmoduleModel.Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩)

theorem comap_map_eq2 (h : Split2 s r c d) {Z : M.Sub ι} (hDataZ : Z ≤ U.pow ι) :
    U.pow ι ⊓ (Z.map s).comap2 s = Z ⊔ U.mapVector c := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (U.pow ι).1 ⊓ ((Z.map s).comap2 s).1 := hx
    obtain ⟨hxU, hxs⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨z, hz, hzx⟩ := SubmoduleModel.Sub.mem_map2.1 (SubmoduleModel.Sub.mem_comap2.1 hxs)
    have hzMemPow : z ∈ (U.pow ι).1 := hDataZ hz
    have hk : act2 M.W s (x - z) = 0 := by rw [map_sub, hzx, sub_self]
    have hd : act2 M.W d (x - z) ∈ U.1 := mem_pow_unit.1 (action_mem_pow d (sub_mem hxU hzMemPow))
    have hcol : x - z ∈ (U.mapVector c).1 := ⟨_, hd, h.reconstruct_of_action_zero hk⟩
    exact Submodule.mem_sup.2 ⟨z, hz, x - z, hcol, add_sub_cancel _ _⟩
  · refine sup_le (le_inf hDataZ (SubmoduleModel.Sub.map_le_iff_le_comap2.1 le_rfl)) ?_
    intro x hx
    obtain ⟨w, hw, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hx
    refine Submodule.mem_inf.2 ⟨colMatrix_action_mem_pow c hw, ?_⟩
    show act2 M.W s (act2 M.W (columnMatrix2 c) w) ∈ (Z.map s).1
    rw [h.action_kernel_vector_zero]
    exact zero_mem _

end Split2

section Rel
variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {s : Matrix κ ι R} {r : Matrix ι κ R} {c : ι → R} {d : Matrix Unit ι R}

theorem rel_sup_right (M : MeasuredSystem.{u} R) (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have e := M.rel_map (1 : Matrix ι ι R) A B
  rwa [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] at e

theorem Split2.rel_pow_inf_comap (h : Split2 s r c d) (M : MeasuredSystem.{u} R) (U : M.toSubmoduleModel.Sub Unit) {Y : M.toSubmoduleModel.Sub κ}
    (hY : Y ≤ U.pow κ) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (U.pow ι ⊓ Y.comap2 s) (U.pow ι ⊓ B.comap2 s) = M.rel Y B := by
  have hP : U.pow ι ⊓ Y.comap2 s ≤ U.pow ι := inf_le_left
  calc M.rel (U.pow ι ⊓ Y.comap2 s) (U.pow ι ⊓ B.comap2 s)
      = M.rel (U.pow ι ⊓ Y.comap2 s) ((U.pow ι ⊓ Y.comap2 s) ⊓ (U.pow ι ⊓ B.comap2 s)) :=
        (M.rel_refl _ _).symm
    _ = M.rel (U.pow ι ⊓ Y.comap2 s) ((U.pow ι ⊓ Y.comap2 s) ⊓ B.comap2 s) := by
        rw [← inf_assoc, inf_eq_left.2 hP]
    _ = M.rel (U.pow ι ⊓ Y.comap2 s) (B.comap2 s) := M.rel_refl _ _
    _ = M.rel ((U.pow ι ⊓ Y.comap2 s).map s ⊔ B) B := (M.rel_map s _ _).symm
    _ = M.rel Y B := by rw [h.map_comap_eq2 U hY, rel_sup_right]

theorem Split2.dim_comap_of_card_succ (h : Split2 s r c d) (M : FiniteRankModel.{u} R) (hc : Fintype.card ι = Fintype.card κ + 1)
    (T : M.Sub κ) : FiniteRankModel.size2 (M := M) (T.comap2 s) = FiniteRankModel.size2 T + M.mass2 := by
  have hsurj : (⊤ : M.Sub ι).map s = ⊤ := by
    have e := h.map_comap_eq2 (⊤ : M.Sub Unit) (Y := ⊤) (by simp)
    rwa [top_pow2, comap_top2, inf_top_eq] at e
  have hBotImageEq : FiniteRankModel.size2 (M := M) ((⊥ : M.Sub κ).comap2 s) = M.mass2 := by
    have e := FiniteRankModel.dim_eq_map_add_ker (M := M) s (⊤ : M.Sub ι)
    rw [hsurj, top_inf_eq, FiniteRankModel.dim_top, FiniteRankModel.dim_top, hc] at e
    push_cast at e
    linear_combination -e
  have e := FiniteRankModel.dim_eq_map_add_ker (M := M) s (T.comap2 s)
  rw [SubmoduleModel.Sub.map_comap_eq2, hsurj, top_inf_eq, inf_eq_right.2 (SubmoduleModel.Sub.comap_mono2 s bot_le), hBotImageEq] at e
  exact e

end Rel

end Sieve
end AuxiliaryTheory
