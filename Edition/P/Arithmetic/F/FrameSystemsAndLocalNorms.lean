/- Reading edition
Defines families of frames indexed by places, constructs their integral sublattices and
archimedean norms, and proves compatibility with scalar multiplication and products.
-/

module
public import P.Arithmetic.A.ArchimedeanFrameEvaluationBounds
public import P.Arithmetic.L.LocalParameterClosureViaGaussNorms

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

variable (F K Φ) in
structure FrameSystem where
  frame : Φ → Frame F K
  initialData6 : HeightOneSpectrum (𝓞 F) → Set Φ
  parameterData : InfinitePlace F → Set Φ
  cellNonempty : ∀ l, (initialData6 l).Nonempty
  vertNonempty : ∀ v, (parameterData v).Nonempty

def Frame.trivializedProductTraceCoeff (η : Frame F K) (k : ℕ) {m : ℕ} (g : Fin m → K) (γ : Fin m → ℕ) (i : ℕ) (s : K) : F :=
  (η.tracePoly (η.triv k s * ∏ a, η.triv k (g a) ^ γ a)).coeff i

namespace FrameSystem

variable (S : FrameSystem F K Φ)

def localLattice (E : Submodule F K) (k : ℕ) (l : HeightOneSpectrum (𝓞 F)) : Submodule (𝓞 F) K where
  carrier := {s | s ∈ E ∧ ∀ c ∈ S.initialData6 l, (S.frame c).triv k s ∈ (S.frame c).localIntegralClosure l}
  zero_mem' := ⟨zero_mem _, fun c _ => by rw [map_zero]; exact zero_mem _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun c hc => by rw [map_add]; exact add_mem (h.2 c hc) (h'.2 c hc)⟩
  smul_mem' a s h := by
    rw [← algebraMap_smul F a s]
    exact ⟨E.smul_mem _ h.1, fun c hc => by
      rw [map_smul]; exact Frame.smul_mem_order_ring (l.valuation_le_one a) (h.2 c hc)⟩

def levelLattice (E : Submodule F K) (k : ℕ) : Submodule (𝓞 F) K := ⨅ l, S.localLattice E k l

def norm (B k : ℕ) (v : InfinitePlace F) (s : K) : ℝ :=
  ⨆ c : S.parameterData v, (S.frame c).matrixHeight v B ((S.frame c).triv k s)

structure FrameBounds (E : Submodule F K) (k n D : ℕ) : Prop where
  degree_le : ∀ c, (S.frame c).degree3 ≤ n
  isBounded : ∀ c, ∀ s ∈ E, (S.frame c).HasPoleBound2 D ((S.frame c).triv k s)

variable {S} {E E' E'' : Submodule F K} {l : HeightOneSpectrum (𝓞 F)} {v : InfinitePlace F} {B k j : ℕ} {s t : K}

theorem mem_localLattice : s ∈ S.localLattice E k l ↔
    s ∈ E ∧ ∀ c ∈ S.initialData6 l, (S.frame c).triv k s ∈ (S.frame c).localIntegralClosure l := Iff.rfl

theorem mem_unit_sublattice_iff : s ∈ S.levelLattice E k ↔ ∀ l, s ∈ S.localLattice E k l := Submodule.mem_iInf _

private theorem height_one_spectrum_nonempty : Nonempty (HeightOneSpectrum (𝓞 F)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 F)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField F)⟩⟩

theorem mem_of_mem_unit_sublattice (h : s ∈ S.levelLattice E k) : s ∈ E := by
  obtain ⟨l⟩ := height_one_spectrum_nonempty (F := F)
  exact (mem_unit_sublattice_iff.1 h l).1

theorem smul_mem_local_lattice {c : F} (hc : l.valuation F c ≤ 1) (h : s ∈ S.localLattice E k l) : c • s ∈ S.localLattice E k l :=
  ⟨E.smul_mem c h.1, fun c' hc' => by rw [map_smul]; exact Frame.smul_mem_order_ring hc (h.2 c' hc')⟩

theorem mul_mem_local_lattice (h : s ∈ S.localLattice E k l) (h' : t ∈ S.localLattice E' j l) (hE : s * t ∈ E'') :
    s * t ∈ S.localLattice E'' (k + j) l :=
  ⟨hE, fun c hc => by rw [Frame.triv_add_mul]; exact mul_mem (h.2 c hc) (h'.2 c hc)⟩

omit [NumberField F] in
private theorem triv_prod (η : Frame F K) (k : ℕ) {m : ℕ} (u : Fin m → K) :
    η.triv (k * m) (∏ i, u i) = ∏ i, η.triv k (u i) := by
  simp [Finset.prod_mul_distrib, pow_mul]

theorem prod_mem_unit_sublattice {m : ℕ} {u : Fin m → K} (h : ∀ i, u i ∈ S.levelLattice E k) (hE : ∏ i, u i ∈ E') :
    ∏ i, u i ∈ S.levelLattice E' (k * m) := by
  refine mem_unit_sublattice_iff.2 fun l => ⟨hE, fun c hc => ?_⟩
  rw [triv_prod]
  exact Subring.prod_mem _ fun i _ => (mem_unit_sublattice_iff.1 (h i) l).2 c hc

theorem mem_local_lattice_iff_of_singleton {c : Φ} (hc : S.initialData6 l = {c}) {W : ValuationSubring K} {y : K} {G : F[X][Y]}
    (hW : (S.frame c).IntegralPlaneModel l W y G) {n D : ℕ} (hE : S.FrameBounds E k n D) :
    s ∈ S.localLattice E k l ↔ s ∈ E ∧ (S.frame c).triv k s ∈ W := by
  rw [mem_localLattice, hc]
  simp only [Set.mem_singleton_iff, forall_eq]
  exact and_congr_right fun hs => ⟨hW.mem_of_mem_local_integral_closure, hW.mem_local_integral_closure (hE.isBounded c s hs).1⟩

variable [Finite Φ]

omit [NumberField F] in
theorem frame_norm_le_norm {c : Φ} (hc : c ∈ S.parameterData v) (s : K) :
    (S.frame c).matrixHeight v B ((S.frame c).triv k s) ≤ S.norm B k v s :=
  le_ciSup (f := fun c : S.parameterData v => (S.frame c).matrixHeight v B ((S.frame c).triv k s))
    (Finite.bddAbove_range _) ⟨c, hc⟩

omit [NumberField F] in
theorem exists_frame_norm_eq (s : K) :
    ∃ c ∈ S.parameterData v, S.norm B k v s = (S.frame c).matrixHeight v B ((S.frame c).triv k s) := by
  have := (S.vertNonempty v).to_subtype
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite
    (f := fun c : S.parameterData v => (S.frame c).matrixHeight v B ((S.frame c).triv k s))
  exact ⟨c.1, c.2, hc.symm⟩

theorem norm_nonneg2 (s : K) : 0 ≤ S.norm B k v s := by
  obtain ⟨c, -, h⟩ := S.exists_frame_norm_eq (B := B) (k := k) (v := v) s
  rw [h]
  exact Frame.matrixHeight_nonneg _

theorem norm_add_le4 (s t : K) : S.norm B k v (s + t) ≤ S.norm B k v s + S.norm B k v t := by
  obtain ⟨c, hc, h⟩ := S.exists_frame_norm_eq (B := B) (k := k) (v := v) (s + t)
  rw [h, map_add]
  exact (Frame.matrixHeight_add_le _ _).trans (add_le_add (frame_norm_le_norm hc s) (frame_norm_le_norm hc t))

omit [NumberField F] [Finite Φ] in
theorem norm_smul2 (c : F) (s : K) : S.norm B k v (c • s) = v c * S.norm B k v s := by
  simp only [norm, map_smul, Frame.matrixHeight_smul]
  exact (Real.mul_iSup_of_nonneg (by positivity) _).symm

theorem norm_mul_le3 (s t : K) : S.norm B (k + j) v (s * t) ≤ S.norm B k v s * S.norm B j v t := by
  obtain ⟨c, hc, h⟩ := S.exists_frame_norm_eq (B := B) (k := k + j) (v := v) (s * t)
  rw [h, Frame.triv_add_mul]
  exact (Frame.matrixHeight_mul_le _ _).trans
    (mul_le_mul (frame_norm_le_norm hc s) (frame_norm_le_norm hc t) (Frame.matrixHeight_nonneg _) (norm_nonneg2 s))

theorem norm_prod_le2 {m : ℕ} (u : Fin m → K) : S.norm B (k * m) v (∏ i, u i) ≤ ∏ i, S.norm B k v (u i) := by
  induction m with
  | zero =>
    simp only [mul_zero, Fin.prod_univ_zero]
    obtain ⟨c, -, h⟩ := S.exists_frame_norm_eq (B := B) (k := 0) (v := v) 1
    have h1 := Frame.matrixHeight_pow (η := S.frame c) (v := v) (B := B) 1 0
    simp only [pow_zero] at h1
    simp [h, h1]
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, show k * (m + 1) = k + k * m by ring]
    exact (norm_mul_le3 _ _).trans (mul_le_mul_of_nonneg_left (ih _) (norm_nonneg2 _))

end FrameSystem

end ArithmeticCore.FrobeniusProjectiveFiltration
