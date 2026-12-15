/- Reading edition
Rescales a square to the unit square and interpolates geodesic spaces over it, showing
short off diagonal corner maps give 1-Lipschitz interpolations that become isometric in
the near extremal limit.
-/

module

public import P.Auxiliary.M.MetricSquareBilinearInterpolationPart2

@[expose] public section

open Set Filter Topology

namespace AuxiliaryTheory

namespace Helpers6

theorem exists_ultralimit_geodesic {P : ℕ → Type} (G : ∀ n, GeodesicValuation (P n)) (o : ∀ n, P n)
    (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeodesicValuation Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.interp p q r) = (G n).interp (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  obtain ⟨F, hF, -⟩ := TensorValuation.exists_ultralimit 𝒰 (fun n => (G n).toTensorValuation.comap2 fun q : Q => q.1 n)
    fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ => ⟨b + b', Eventually.of_forall fun n => by
      have := (G n).d_triangle (p n) (o n) (q n)
      rw [(G n).d_comm (p n) (o n)] at this
      simp only [TensorValuation.comap_d]
      linarith [hb n, hb' n]⟩
  have hg : ∀ (p q : Q) (r : ℝ), r ∈ Icc (0 : ℝ) 1 →
      ∃ b, ∀ n, (G n).d (o n) ((G n).interp (p.1 n) (q.1 n) r) ≤ b := by
    rintro ⟨p, b, hb⟩ ⟨q, b', hb'⟩ r hr
    refine ⟨b + (b + b'), fun n => ?_⟩
    have h1 := (G n).d_triangle (o n) (p n) ((G n).interp (p n) (q n) r)
    have h2 := (G n).d_triangle (p n) (o n) (q n)
    have h3 := mul_le_of_le_one_left ((G n).d_nonneg (p n) (q n)) hr.2
    rw [((G n).interp_spec _ _ r hr).1] at h1
    rw [(G n).d_comm (p n) (o n)] at h2
    linarith [hb n, hb' n]
  let interp : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).interp (p.1 n) (q.1 n) r, hg p q r hr⟩ else p
  have hπ : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (interp p q r).1 n = (G n).interp (p.1 n) (q.1 n) r :=
    fun n p q r hr => by simp only [interp, hr, ↓reduceDIte]
  have hd : ∀ p q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa using TensorValuation.tendsto_d hF p q
  refine ⟨Q, ⟨F, interp, fun p q r hr => ?_⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩,
    hπ, hd⟩
  have e := fun n => (G n).interp_spec (p.1 n) (q.1 n) r hr
  refine ⟨tendsto_nhds_unique (hd p (interp p q r)) ?_, tendsto_nhds_unique (hd (interp p q r) q) ?_⟩
  · simpa only [hπ _ p q r hr, fun n => (e n).1] using (hd p q).const_mul r
  · simpa only [hπ _ p q r hr, fun n => (e n).2] using (hd p q).const_mul (1 - r)

variable {Λ P : Type} {pos : Λ → EuclideanPlane} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def rescaleUnit (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem rescaleUnit_mem_Icc (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : rescaleUnit R t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

theorem rescaleUnit_sub_mul (hR : 0 < R) (s t : ℝ) : (rescaleUnit R s - rescaleUnit R t) * (2 * R) = s - t := by
  rw [rescaleUnit, rescaleUnit, ← sub_div, div_mul_cancel₀ _ (by positivity)]
  ring

theorem rescaleUnit_self (hR : 0 < R) : rescaleUnit R R = 1 := by
  rw [rescaleUnit, div_eq_one_iff_eq (by positivity)]
  ring

theorem rescaleUnit_neg : rescaleUnit R (-R) = 0 := by
  simp [rescaleUnit]

theorem dist_sq_rescale (hR : 0 < R) (a b : EuclideanPlane) :
    dist a b ^ 2 =
      (2 * R) ^ 2 * ((rescaleUnit R (a 0) - rescaleUnit R (b 0)) ^ 2 + (rescaleUnit R (a 1) - rescaleUnit R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    ← rescaleUnit_sub_mul hR (a 0), ← rescaleUnit_sub_mul hR (a 1)]
  ring

noncomputable def squareInterp (G : GeodesicValuation P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlane) : P :=
  squareInterp2 G (k false false) (k true false) (k true true) (k false true) (rescaleUnit R (a 0)) (rescaleUnit R (a 1))

def IsShortOffDiagonal (pos : Λ → EuclideanPlane) (c : Bool → Bool → Λ) (G : GeodesicValuation P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h0 := congrArg (fun x => pos x 0) h
  have h1 := congrArg (fun x => pos x 1) h
  cases i <;> cases j <;> cases i' <;> cases j' <;> simp [hc] at h0 h1 ⊢ <;> linarith

theorem IsShortOffDiagonal.gridCorner {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) (i j : Bool) {p : Λ}
    (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) :=
  h _ _ fun i' j' he => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨rfl, rfl⟩ := corner_injective hR hc h1
    exact hp h2

theorem dist_corner_sq (i j : Bool) (a : EuclideanPlane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 *
      (((if i then 1 else 0) - rescaleUnit R (a 0)) ^ 2 + ((if j then 1 else 0) - rescaleUnit R (a 1)) ^ 2) := by
  rw [dist_sq_rescale hR, hc]
  cases i <;> cases j <;> simp [rescaleUnit_self hR, rescaleUnit_neg]

theorem IsShortOffDiagonal.homogeneous_vanish_of_generic {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) {i j i' j' : Bool}
    (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.gridCorner hR hc i j fun he => ?_).trans
    ((pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_)
  · obtain ⟨rfl, rfl⟩ := corner_injective hR hc he
    cases i <;> cases j <;> simp at hij
  · rw [dist_corner_sq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [rescaleUnit_self hR, rescaleUnit_neg] at hij ⊢

private theorem IsShortOffDiagonal.adjacent_corners_dist_aux {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) (i j i' j' : Bool)
    (hij : (i == i') ≠ (j == j') := by decide) : G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R :=
  h.homogeneous_vanish_of_generic hR hc hij

theorem IsShortOffDiagonal.squareInterp_dist_le_l1 {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) {a a' : EuclideanPlane}
    (ha : ∀ i, |a i| ≤ R) (ha' : ∀ i, |a' i| ≤ R) :
    G.d (squareInterp G (fun i j => ι (c i j)) R a) (squareInterp G (fun i j => ι (c i j)) R a') ≤
      |a 0 - a' 0| + |a 1 - a' 1| := by
  have e : ∀ s t, |rescaleUnit R s - rescaleUnit R t| * (2 * R) = |s - t| := fun s t => by
    rw [← rescaleUnit_sub_mul hR s t, abs_mul, abs_of_pos (mul_pos two_pos hR)]
  rw [← e (a 0), ← e (a 1)]
  exact dist_squareInterp_le_l1 (h.adjacent_corners_dist_aux hR hc false false true false)
    (h.adjacent_corners_dist_aux hR hc true false true true) (h.adjacent_corners_dist_aux hR hc true true false true)
    (h.adjacent_corners_dist_aux hR hc false true false false) (rescaleUnit_mem_Icc hR (ha 0)) (rescaleUnit_mem_Icc hR (ha 1))
    (rescaleUnit_mem_Icc hR (ha' 0)) (rescaleUnit_mem_Icc hR (ha' 1))

theorem IsShortOffDiagonal.squareInterp_dist_eq_of_long_diagonals {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) +
      G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (squareInterp G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq := square_of_diagonal_sum_ge G.toTensorValuation (h.adjacent_corners_dist_aux hR hc false false true false)
    (h.adjacent_corners_dist_aux hR hc true false true true) (h.adjacent_corners_dist_aux hR hc true true false true)
    (h.adjacent_corners_dist_aux hR hc false true false false) (by rw [G.d_comm (ι (c false false))]; linarith)
  have key : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 * (((if i then 1 else 0) -
      rescaleUnit R (pos p 0)) ^ 2 + ((if j then 1 else 0) - rescaleUnit R (pos p 1)) ^ 2) := fun i j => by
    rw [← dist_corner_sq hR hc]
    by_cases hp' : p = c (!i) (!j)
    · subst hp'
      rw [dist_corner_sq hR hc, hc (!i) (!j)]
      cases i <;> cases j <;> simp [rescaleUnit_self hR, rescaleUnit_neg, G.d_comm (ι (c true true)),
        G.d_comm (ι (c false true)), sq.ac, sq.rowSchedule] <;> nlinarith
    · exact pow_le_pow_left₀ (G.d_nonneg _ _) (h.gridCorner hR hc i j hp') 2
  simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte] at key
  obtain ⟨⟨haAux, absKillingDet⟩, hDefinedOver, hcAux⟩ := key
  refine (sq_eq_sq₀ (G.d_nonneg _ _) dist_nonneg).1 ?_
  rw [dist_sq_rescale hR]
  exact sq.dist_squareInterp_sq_eq ⟨by linarith, by linarith, by linarith, by linarith⟩ (rescaleUnit_mem_Icc hR (hp 0))
    (rescaleUnit_mem_Icc hR (hp 1)) (rescaleUnit_mem_Icc hR (ha 0)) (rescaleUnit_mem_Icc hR (ha 1))

theorem IsShortOffDiagonal.bound {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases hp : p = c true true
  · subst hp
    linarith [G.d_triangle (ι (c false false)) (ι (c true false)) (ι (c true true)),
      h.adjacent_corners_dist_aux hR hc false false true false, h.adjacent_corners_dist_aux hR hc true false true true,
      dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.gridCorner hR hc false false hp]

theorem tendsto_squareInterp_dist {P : ℕ → Type} (G : ∀ n, GeodesicValuation (P n)) (ι : ∀ n, Λ → P n)
    (h : ∀ n, IsShortOffDiagonal pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) +
        (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (squareInterp (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hlift, hπ, hlim⟩ := exists_ultralimit_geodesic G (fun n => ι n (c false false))
    (hyperfilter ℕ)
  choose ι' hι' using fun l => hlift (fun n => ι n l) ⟨_, fun n => (h n).bound hR hc l⟩
  have hd' : ∀ l m, Tendsto (fun n => (G n).d (ι n l) (ι n m)) (hyperfilter ℕ)
      (𝓝 (H.d (ι' l) (ι' m))) := fun l m => by
    simpa only [hι'] using hlim (ι' l) (ι' m)
  have hS : IsShortOffDiagonal pos c H ι' := fun l m hlm => le_of_tendsto' (hd' l m) fun n => h n l m hlm
  have hdiag := le_of_tendsto_of_tendsto' ((tendsto_const_nhds (x := 4 * √2 * R)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop))
    ((hd' _ _).add (hd' _ _)) hd
  rw [sub_zero] at hdiag
  have key := hlim (squareInterp H (fun i j => ι' (c i j)) R a) (ι' p)
  rw [hS.squareInterp_dist_eq_of_long_diagonals hR hc hdiag ha hp] at key
  simpa only [squareInterp, squareInterp2, hπ, hι', rescaleUnit_mem_Icc hR (ha 0), rescaleUnit_mem_Icc hR (ha 1)] using key

end

end Helpers6

end AuxiliaryTheory
