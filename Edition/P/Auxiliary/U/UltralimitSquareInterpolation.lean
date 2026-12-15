/- Reading edition
Builds ultralimits of geodesic valuations and interpolates a square bilinearly from four
corner points, rescaling coordinates from [−R,R] to [0,1], and shows interpolated
distances converge to Euclidean distances when diagonals are nearly maximal.
-/

module

public import P.Auxiliary.G.GeodesicSquareDistanceRigidity

@[expose] public section

open Set Filter Topology

namespace AuxiliaryTheory

namespace SquareGeometry

theorem exists_ultralimit_geodesic {P : ℕ → Type} (G : ∀ n, GeodesicValuation (P n)) (o : ∀ n, P n) (𝒰 : Ultrafilter ℕ) :
    ∃ (Q : Type) (H : GeodesicValuation Q) (π : ∀ n, Q → P n),
      (∀ x : ∀ n, P n, (∃ b, ∀ n, (G n).d (o n) (x n) ≤ b) → ∃ q, ∀ n, π n q = x n) ∧
      (∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, π n (H.interp p q r) = (G n).interp (π n p) (π n q) r) ∧
      ∀ p q, Tendsto (fun n => (G n).d (π n p) (π n q)) 𝒰 (𝓝 (H.d p q)) := by
  classical
  let Q := {x : ∀ n, P n // ∃ b, ∀ n, (G n).d (o n) (x n) ≤ b}
  have bdd : ∀ p q : Q, ∃ b, ∀ n, (G n).d (p.1 n) (q.1 n) ≤ b := fun ⟨p, b, hb⟩ ⟨q, b', hb'⟩ =>
    ⟨b + b', fun n => ((G n).d_triangle _ (o n) _).trans (add_le_add ((G n).d_comm _ _ ▸ hb n) (hb' n))⟩
  obtain ⟨F, hF, -⟩ := TensorValuation.exists_ultralimit 𝒰 (fun n => (G n).comap2 fun q : Q => q.1 n) fun p q =>
    (bdd p q).imp fun b hb => .of_forall fun n => by rw [TensorValuation.comap_d]; exact hb n
  have lim : ∀ p q : Q, Tendsto (fun n => (G n).d (p.1 n) (q.1 n)) 𝒰 (𝓝 (F.d p q)) := fun p q => by
    simpa only [TensorValuation.comap_d] using TensorValuation.tendsto_d hF p q
  have hSegmentBounded : ∀ p q : Q, ∀ r ∈ Icc (0 : ℝ) 1, ∃ b, ∀ n, (G n).d (o n) ((G n).interp (p.1 n) (q.1 n) r) ≤ b :=
    fun p q r hr => by
      obtain ⟨b, hb⟩ := p.2
      obtain ⟨b', hb'⟩ := bdd p q
      refine ⟨b + b', fun n => ((G n).d_triangle _ (p.1 n) _).trans (add_le_add (hb n) ?_)⟩
      rw [((G n).hSegDist _ _ r hr).1]
      exact (mul_le_of_le_one_left ((G n).d_nonneg _ _) hr.2).trans (hb' n)
  let interp : Q → Q → ℝ → Q := fun p q r =>
    if hr : r ∈ Icc (0 : ℝ) 1 then ⟨fun n => (G n).interp (p.1 n) (q.1 n) r, hSegmentBounded p q r hr⟩ else p
  have hGeom2 : ∀ n p q, ∀ r ∈ Icc (0 : ℝ) 1, (interp p q r).1 n = (G n).interp (p.1 n) (q.1 n) r := fun n p q r hr => by
    simp only [interp, dite_eq_left hr]
  refine ⟨Q, ⟨F, interp, fun p q r hr => ⟨?_, ?_⟩⟩, fun n q => q.1 n, fun x hx => ⟨⟨x, hx⟩, fun _ => rfl⟩, hGeom2, lim⟩
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul r).congr fun n => ?_)
    rw [hGeom2 n p q r hr, ((G n).hSegDist _ _ r hr).1]
  · refine tendsto_nhds_unique (lim _ _) (((lim p q).const_mul (1 - r)).congr fun n => ?_)
    rw [hGeom2 n p q r hr, ((G n).hSegDist _ _ r hr).2]

variable {Λ P : Type} {pos : Λ → EuclideanPlane} {R : ℝ} {c : Bool → Bool → Λ}

noncomputable def rescaleUnit (R t : ℝ) : ℝ := (t + R) / (2 * R)

theorem rescaleUnit_mem_Icc (hR : 0 < R) {t : ℝ} (ht : |t| ≤ R) : rescaleUnit R t ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [(abs_le.1 ht).1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [(abs_le.1 ht).2])⟩

theorem rescaleUnit_sub_mul (hR : 0 < R) (s t : ℝ) : (rescaleUnit R s - rescaleUnit R t) * (2 * R) = s - t := by
  unfold rescaleUnit; field_simp; ring

theorem rescaleUnit_self (hR : 0 < R) : rescaleUnit R R = 1 := by
  unfold rescaleUnit; field_simp; ring

theorem rescaleUnit_neg : rescaleUnit R (-R) = 0 := by simp [rescaleUnit]

theorem dist_sq_eq_norm_sq_sub_inner (hR : 0 < R) (a b : EuclideanPlane) :
    dist a b ^ 2 = (2 * R) ^ 2 * ((rescaleUnit R (a 0) - rescaleUnit R (b 0)) ^ 2 + (rescaleUnit R (a 1) - rescaleUnit R (b 1)) ^ 2) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, ← rescaleUnit_sub_mul hR (a 0),
    ← rescaleUnit_sub_mul hR (a 1)]
  ring

noncomputable def squareInterp (G : GeodesicValuation P) (k : Bool → Bool → P) (R : ℝ) (a : EuclideanPlane) : P :=
  squareInterp2 G (k false false) (k true false) (k true true) (k false true) (rescaleUnit R (a 0)) (rescaleUnit R (a 1))

def IsShortOffDiagonal (pos : Λ → EuclideanPlane) (c : Bool → Bool → Λ) (G : GeodesicValuation P) (ι : Λ → P) : Prop :=
  ∀ p q : Λ, (∀ i j, (p, q) ≠ (c i j, c (!i) (!j))) → G.d (ι p) (ι q) ≤ dist (pos p) (pos q)

section
variable (hR : 0 < R) (hc : ∀ i j, pos (c i j) = !₂[if i then R else -R, if j then R else -R])
include hR hc

theorem corner_injective {i j i' j' : Bool} (h : c i j = c i' j') : i = i' ∧ j = j' := by
  have h' := (hc i j).symm.trans ((congrArg pos h).trans (hc i' j'))
  have h0 : (if i then R else -R) = if i' then R else -R := congrArg (· 0) h'
  have h1 : (if j then R else -R) = if j' then R else -R := congrArg (· 1) h'
  constructor
  · cases i <;> cases i' <;> simp at h0 ⊢ <;> linarith
  · cases j <;> cases j' <;> simp at h1 ⊢ <;> linarith

theorem IsShortOffDiagonal.gridCorner {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) (i j : Bool) {p : Λ} (hp : p ≠ c (!i) (!j)) :
    G.d (ι (c i j)) (ι p) ≤ dist (pos (c i j)) (pos p) := by
  refine h _ _ fun i' j' he => hp ?_
  obtain ⟨rfl, rfl⟩ := corner_injective hR hc (congrArg Prod.fst he)
  exact congrArg Prod.snd he

theorem dist_corner_sq (i j : Bool) (a : EuclideanPlane) : dist (pos (c i j)) a ^ 2 =
    (2 * R) ^ 2 * (((if i then 1 else 0) - rescaleUnit R (a 0)) ^ 2 + ((if j then 1 else 0) - rescaleUnit R (a 1)) ^ 2) := by
  rw [dist_sq_eq_norm_sq_sub_inner hR, hc]
  cases i <;> cases j <;> simp [rescaleUnit_self hR, rescaleUnit_neg]

theorem IsShortOffDiagonal.homogeneous_vanish_of_generic {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) {i j i' j' : Bool} (hij : (i == i') ≠ (j == j')) :
    G.d (ι (c i j)) (ι (c i' j')) ≤ 2 * R := by
  refine (h.gridCorner hR hc i j fun he => hij ?_).trans (le_of_sq_le_sq ?_ (by positivity))
  · obtain ⟨rfl, rfl⟩ := corner_injective hR hc he
    cases i <;> cases j <;> rfl
  · rw [dist_corner_sq hR hc, hc]
    cases i <;> cases j <;> cases i' <;> cases j' <;> simp [rescaleUnit_self hR, rescaleUnit_neg] at hij ⊢

theorem IsShortOffDiagonal.squareInterp_dist_le_l1 {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) {a a' : EuclideanPlane} (ha : ∀ i, |a i| ≤ R)
    (ha' : ∀ i, |a' i| ≤ R) :
    G.d (squareInterp G (fun i j => ι (c i j)) R a) (squareInterp G (fun i j => ι (c i j)) R a') ≤ |a 0 - a' 0| + |a 1 - a' 1| := by
  refine (dist_squareInterp_le_l1 (L := 2 * R) (h.homogeneous_vanish_of_generic hR hc (by simp)) (h.homogeneous_vanish_of_generic hR hc (by simp)) (h.homogeneous_vanish_of_generic hR hc (by simp))
    (h.homogeneous_vanish_of_generic hR hc (by simp)) (rescaleUnit_mem_Icc hR (ha 0)) (rescaleUnit_mem_Icc hR (ha 1)) (rescaleUnit_mem_Icc hR (ha' 0))
    (rescaleUnit_mem_Icc hR (ha' 1))).trans_eq ?_
  rw [← rescaleUnit_sub_mul hR (a 0), ← rescaleUnit_sub_mul hR (a 1), abs_mul _ (2 * R), abs_mul _ (2 * R),
    abs_of_pos (show 0 < 2 * R by positivity)]

theorem IsShortOffDiagonal.squareInterp_dist_eq_of_long_diagonals {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι)
    (hd : 4 * √2 * R ≤ G.d (ι (c true true)) (ι (c false false)) + G.d (ι (c true false)) (ι (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    G.d (squareInterp G (fun i j => ι (c i j)) R a) (ι p) = dist a (pos p) := by
  have sq : IsMetricSquare G.toTensorValuation (2 * R) (ι (c false false)) (ι (c true false)) (ι (c true true)) (ι (c false true)) :=
    square_of_diagonal_sum_ge _ (h.homogeneous_vanish_of_generic hR hc (by simp)) (h.homogeneous_vanish_of_generic hR hc (by simp)) (h.homogeneous_vanish_of_generic hR hc (by simp))
      (h.homogeneous_vanish_of_generic hR hc (by simp)) (by rw [G.d_comm (ι (c false false))]; linarith)
  have controlled_approx_of_same_point : ∀ i j, G.d (ι (c i j)) (ι p) ^ 2 ≤ (2 * R) ^ 2 *
      (((if i then 1 else 0) - rescaleUnit R (pos p 0)) ^ 2 + ((if j then 1 else 0) - rescaleUnit R (pos p 1)) ^ 2) := fun i j => by
    by_cases he : p = c (!i) (!j)
    · have diag : G.d (ι (c i j)) (ι (c (!i) (!j))) ^ 2 = 2 * (2 * R) ^ 2 := by
        cases i <;> cases j
        exacts [sq.ac, G.d_comm _ _ ▸ sq.rowSchedule, sq.rowSchedule, G.d_comm _ _ ▸ sq.ac]
      rw [he, diag, hc]
      cases i <;> cases j <;> simp [rescaleUnit_self hR, rescaleUnit_neg] <;> linarith
    · rw [← dist_corner_sq hR hc]
      exact pow_le_pow_left₀ (G.d_nonneg _ _) (h.gridCorner hR hc i j he) 2
  refine (sq_eq_sq₀ (G.d_nonneg _ _) dist_nonneg).1 ?_
  rw [dist_sq_eq_norm_sq_sub_inner hR]
  exact sq.dist_squareInterp_sq_eq ⟨by simpa using controlled_approx_of_same_point false false, by simpa using controlled_approx_of_same_point true false, by simpa using controlled_approx_of_same_point true true,
    by simpa using controlled_approx_of_same_point false true⟩ (rescaleUnit_mem_Icc hR (hp 0)) (rescaleUnit_mem_Icc hR (hp 1)) (rescaleUnit_mem_Icc hR (ha 0)) (rescaleUnit_mem_Icc hR (ha 1))

theorem IsShortOffDiagonal.bound {G : GeodesicValuation P} {ι : Λ → P} (h : IsShortOffDiagonal pos c G ι) (p : Λ) :
    G.d (ι (c false false)) (ι p) ≤ dist (pos (c false false)) (pos p) + 4 * R := by
  by_cases he : p = c true true
  · have := G.d_triangle (ι (c false false)) (ι (c true false)) (ι (c true true))
    have h₁ := h.homogeneous_vanish_of_generic hR hc (i := false) (j := false) (i' := true) (j' := false) (by simp)
    have h₂ := h.homogeneous_vanish_of_generic hR hc (i := true) (j := false) (i' := true) (j' := true) (by simp)
    rw [he]
    linarith [dist_nonneg (x := pos (c false false)) (y := pos (c true true))]
  · linarith [h.gridCorner hR hc false false he]

theorem tendsto_squareInterp_dist {P : ℕ → Type} (G : ∀ n, GeodesicValuation (P n)) (ι : ∀ n, Λ → P n) (h : ∀ n, IsShortOffDiagonal pos c (G n) (ι n))
    (hd : ∀ n : ℕ, 4 * √2 * R - 1 / (n + 1) ≤
      (G n).d (ι n (c true true)) (ι n (c false false)) + (G n).d (ι n (c true false)) (ι n (c false true)))
    {a : EuclideanPlane} (ha : ∀ i, |a i| ≤ R) {p : Λ} (hp : ∀ i, |pos p i| ≤ R) :
    Tendsto (fun n => (G n).d (squareInterp (G n) (fun i j => ι n (c i j)) R a) (ι n p)) (hyperfilter ℕ)
      (𝓝 (dist a (pos p))) := by
  obtain ⟨Q, H, π, hsurj, hGeom2, hlim⟩ := exists_ultralimit_geodesic G (fun n => ι n (c false false)) (hyperfilter ℕ)
  choose ι' hι using fun p => hsurj (fun n => ι n p) ⟨_, fun n => (h n).bound hR hc p⟩
  have short : IsShortOffDiagonal pos c H ι' := fun p q hpq =>
    le_of_tendsto' (hlim _ _) fun n => by rw [hι, hι]; exact h n p q hpq
  have full : 4 * √2 * R - 0 ≤
      H.d (ι' (c true true)) (ι' (c false false)) + H.d (ι' (c true false)) (ι' (c false true)) :=
    le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop))
      ((hlim _ _).add (hlim _ _)) fun n => by simpa only [hι] using hd n
  rw [← short.squareInterp_dist_eq_of_long_diagonals hR hc (by linarith) ha hp]
  refine (hlim _ _).congr fun n => ?_
  simp only [squareInterp, squareInterp2, hGeom2 n _ _ _ (rescaleUnit_mem_Icc hR (ha 0)), hGeom2 n _ _ _ (rescaleUnit_mem_Icc hR (ha 1)), hι]

end

end SquareGeometry

end AuxiliaryTheory
