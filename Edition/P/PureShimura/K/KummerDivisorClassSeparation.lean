/- Reading edition
Constructs a subgroup of divisors containing images of local congruence units and prime-th
multiples yet omitting some prime divisor, assuming a non-power unit satisfying local
Kummer-type conditions outside a finite set.
-/

import P.PureShimura.P.PlaceExtensionsAndGaloisNormDescent

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PairingBoxLowerBound
open NumberField IsDedekindDomain HeightOneSpectrum WithZero Module
open scoped Classical
variable {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] [Algebra L K] [IsGalois L K] {R : Set (Place2 L)} {l : ℕ}

theorem mem_of_eq_mem {M : Type} [AddGroup M] {H : AddSubgroup M} {a b : M} (e : a = b) (m : b ∈ H) : a ∈ H := e ▸ m
variable (L) in
def Frame2 (w : Place2 K) : Prop := ∀ g : Gal(K/L), placeAct g w = w → g = 1
theorem card_galois_orbit_eq_one {w v : Place2 K} (h : Frame2 L v) (e : down2 L w = down2 L v) : (∑ g : Gal(K/L), if placeAct g w = v then (1 : ℤ) else 0) = 1 := by
  obtain ⟨g, rfl⟩ := exists_supported_translate_relation e.symm
  refine (Finset.sum_eq_single g⁻¹ (fun a _ n => if_neg fun z => n (eq_inv_of_mul_eq_one_right (h (g * a) z))) (by simp)).trans (if_pos ?_)
  exact congrArg (placeAct · v) (mul_inv_cancel g)
theorem Frame2.isJacobianMinor {w : Place2 K} (h : Frame2 L w) : Compatible4 (algebraMap L K) w := (eval2 (L := L) w).elim fun _ e => PairingBoxLowerBound.isJacobianMinor ((e w rfl).trans (card_galois_orbit_eq_one h rfl))
omit [NumberField L] [NumberField K] [IsGalois L K] in
theorem all [FiniteDimensional L K] {σ : Gal(K/L)} (s : ∀ g, g ∈ Subgroup.zpowers σ) {P : Gal(K/L) → Prop} (a : P 1)
    (b : ∀ g, P g → P (σ * g)) (g : Gal(K/L)) : P g := by
  obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (s g)
  induction n with
  | zero => exact a
  | succ n ih => exact (congrArg P (pow_succ' σ n)).mpr (b _ ih)

def valuationImage (R S : Set (Place2 L)) (Y T : AddSubgroup (AdditiveUnits L)) : AddSubgroup (Divisor4 L) where
  carrier := {d | ∃ z ∈ Y, ∃ x ∈ T, ∀ v ∉ R, d v = ord2 v z + if v ∈ S then 0 else ord2 v x}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  add_mem' := fun ⟨z, a, x, b, e⟩ ⟨z', a', x', b', e'⟩ => ⟨z + z', add_mem a a', x + x', add_mem b b', fun v m => by
    rw [Finsupp.add_apply, e v m, e' v m, map_add, map_add]; split_ifs <;> ring⟩
  neg_mem' := fun ⟨z, a, x, b, e⟩ => ⟨-z, neg_mem a, -x, neg_mem b, fun v m => by
    rw [Finsupp.neg_apply, e v m, map_neg, map_neg]; split_ifs <;> ring⟩

theorem bounds_pull [IsTotallyComplex L] (p : l.Prime) (d : finrank L K = l) (f : R.Finite) (r : ∀ w : Place2 K, down2 L w ∉ R → Compatible4 (algebraMap L K) w) :
    ∃ (k : ℕ) (H : AddSubgroup (Divisor4 L)), (∀ z ∈ V R k, coordWeight z ∈ H) ∧ (∀ v, l • .single v 1 ∈ H) ∧ (∀ v ∈ R, .single v 1 ∈ H) ∧
      (∀ w : Place2 K, Frame2 L w → .single (down2 L w) 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have := Fact.mk p
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have hCyclic := isCyclic_of_prime_card c
  obtain ⟨σ, s⟩ := hCyclic.exists_generator
  obtain ⟨W, k, hWidthBound, hKSpec, hCoordinateDependence, hComparison⟩ := exists_galois_descent_addSubgroup K f
  obtain ⟨A, a1, a2⟩ := exists_realizing_divisor L
  obtain ⟨B, hBFinite, hBSpec⟩ := exists_realizing_divisor K
  obtain ⟨S, s1, s2, hASubsetS, hBSubsetPreimage⟩ : ∃ S : Set (Place2 L), S.Finite ∧ R ⊆ S ∧ A ⊆ S ∧ B ⊆ down2 L ⁻¹' S := ⟨R ∪ A ∪ down2 L '' B,
    (f.union a1).union (hBFinite.image _), fun _ m => .inl (.inl m), fun _ m => .inl (.inr m), fun w m => .inr ⟨w, m, rfl⟩⟩
  have hPreimageFinite := preimage_finite (algebraMap L K) s1
  let T : AddSubgroup (AdditiveUnits L) := U Sᶜ ⊔ (normHom2 (K := K) L).range ⊔ (W ⊓ U (down2 L ⁻¹' S)).comap (up K)
  let H := valuationImage R S ((V (down2 L ⁻¹' R) k).comap (up K)) T
  have n : ∀ (v : Place2 K) (n : ℤ), (∀ w, down2 L w = down2 L v → (∑ g : Gal(K/L), if placeAct g w = v then 1 else 0) = n) →
      Finsupp.single (down2 L v) n ∈ H := fun v n h => by
    obtain ⟨y, e⟩ := exists_prescribed_orders hPreimageFinite (fun w => if down2 L w ∈ R then 0 else Finsupp.single v 1 w) k
    obtain ⟨π, q⟩ := hBSpec (.single v 1)
    refine ⟨normHom2 L y, by rw [AddSubgroup.mem_comap, up_norm_eq_sum_conjugates]; exact sum_mem fun g _ => galois_preserves_congruence g fun w m => (e w (s2 m)).2 (if_pos m) w rfl, normHom2 L (π - y),
      AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ⟨_, rfl⟩), fun t m => ?_⟩
    obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) t
    have : Finsupp.single (down2 L v) n (down2 L w) = ∑ g : Gal(K/L), Finsupp.single v (1 : ℤ) (placeAct g w) := by
      by_cases z : down2 L w = down2 L v
      · rw [z, Finsupp.single_eq_same, ← h w z]
        exact Finset.sum_congr rfl fun g _ => by rw [Finsupp.single_apply]; exact if_congr eq_comm rfl rfl
      · rw [Finsupp.single_eq_of_ne z]
        exact (Finset.sum_eq_zero fun g _ => Finsupp.single_eq_of_ne fun q : placeAct g w = v => z (q ▸ (under_galois_place_eq w g).symm)).symm
    rw [this, ← (r w m).2, ← (r w m).2]
    split_ifs with z
    · rw [add_zero, order_up_norm_eq_sum_conjugates]
      exact Finset.sum_congr rfl fun g _ => ((e _ (show down2 L (placeAct g w) ∈ S from (under_galois_place_eq w g).symm ▸ z)).1.trans
        (if_neg (by rwa [under_galois_place_eq]))).symm
    · rw [← map_add, ← map_add, ← map_add, add_sub_cancel, order_up_norm_eq_sum_conjugates]
      exact Finset.sum_congr rfl fun g _ => (q _ fun t => z (Set.mem_of_eq_of_mem (under_galois_place_eq w g).symm (hBSubsetPreimage t))).symm
  have n1 := fun w (h : Frame2 L w) => n w 1 fun _ => card_galois_orbit_eq_one h
  refine ⟨k, H, fun z m => ⟨z, map_mem_congruence_preimage _ m, 0, zero_mem _, fun v _ => by simp [divisor_apply3]⟩, fun v => ?_, fun v m =>
    ⟨0, zero_mem _, 0, zero_mem _, fun t q => by simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem m q).symm]⟩, n1,
    not_forall.1 fun top => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) v
    by_cases h : Frame2 L w
    · exact nsmul_mem (n1 w h) l
    obtain ⟨g, e⟩ := not_forall.1 h
    have x := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 e).2) (P := fun a => placeAct a w = w) (act_one5 w)
      fun a q => by rw [act_mul7, (Classical.not_imp.1 e).1, q]
    rw [Finsupp.smul_single, nsmul_one]
    refine n w l fun t q => ?_
    obtain ⟨a, rfl⟩ := exists_supported_translate_relation q.symm
    simp only [x, if_true, Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card, c]
  have hAllMemT : ∀ x, x ∈ T := fun x => by
    obtain ⟨z, a, y, b, e⟩ := gen (H := H) (d := (coordWeight x).filter (· ∉ S)) fun v _ => top v
    rw [show x = x - z - y + z + y by abel]
    refine add_mem (add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left fun v m => ?_))
      (AddSubgroup.mem_sup_right ⟨hWidthBound a, fun w m => (em (down2 L w ∈ R)).elim (congruence_subgroup_le_unit_subgroup a w) fun q => (order_map_eq_zero_iff _ w z).2 ?_⟩)) b
    · have := e v fun q => m (s2 q)
      rw [Finsupp.filter_apply_pos (· ∉ S) _ m, if_neg (show v ∉ S from m), divisor_apply3] at this
      rw [map_sub, map_sub, this]; ring
    · have := e _ q
      rwa [Finsupp.filter_apply_neg (· ∉ S) _ (not_not.2 m), if_pos (show down2 L w ∈ S from m), add_zero, eq_comm] at this
  let ρ := galoisAction2 L K
  have fx : ∀ c : AdditiveUnits L, (ρ σ - 1) (up K c) = 0 := fun c => sub_eq_zero.2 (ext_of_u_eq (σ.commutes _))
  have cyc : ∀ Y : AddSubgroup (AdditiveUnits K), (∀ g : Gal(K/L), ∀ x ∈ Y, galoisAct2 g x ∈ Y) → ∀ x, galoisAct2 σ x - x ∈ Y → ∀ g : Gal(K/L), galoisAct2 g x - x ∈ Y :=
    fun Y a x b => all s (mem_of_eq_mem (sub_self x) (zero_mem Y)) fun g q => mem_of_eq_mem
      (by rw [map_sub, sub_add_sub_cancel]; rfl) (add_mem (a σ _ q) b)
  have hExistsDescent : ∀ (Y : Set (Place2 L)) x, galoisAct2 σ x - x ∈ U (down2 L ⁻¹' Y) → ∃ e : Divisor4 L, ∀ w, down2 L w ∈ Y → down2 L w ∉ R → ord2 w x = e (down2 L w) :=
    fun Y x a => ⟨(coordWeight (normHom2 L x)).mapRange (· / l) (Int.zero_ediv _), fun w m q => by
      rw [Finsupp.mapRange_apply, divisor_apply3, ← (r w q).2, up_norm_eq_sum_conjugates, map_sum, Finset.sum_congr rfl fun g _ => sub_eq_zero.1
        ((map_sub _ _ _).symm.trans (cyc _ (fun g _ => galois_preserves_unit_subgroup g) x a g w m)), Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, c, nsmul_eq_mul, Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.2 p.ne_zero)]⟩
  have nN : ∀ y, (∑ g, ρ g) y = up K (normHom2 L y) := fun y => (AddMonoidHom.finsetSum_apply _ _ _).trans (up_norm_eq_sum_conjugates y).symm
  have o := (orderOf_eq_card_of_forall_mem_zpowers s).trans c
  obtain ⟨e1, -, e2⟩ := s_unit_finite_rank_formula hPreimageFinite
  have le : V (down2 L ⁻¹' S) k ≤ W ⊓ U (down2 L ⁻¹' S) := le_inf ((antitone_mono (Set.preimage_mono s2) le_rfl).trans hWidthBound) congruence_subgroup_le_unit_subgroup
  have H1 : U (down2 L ⁻¹' S)ᶜ ⊓ (∑ g, ρ g).ker ≤ (U (down2 L ⁻¹' S)ᶜ).map (ρ σ - 1 : AddMonoid.End (AdditiveUnits K)) := fun x m => by
      have hSumNegEqZero : (∑ g, ρ g) (-x) = 0 := by rw [map_neg, show (∑ g, ρ g) x = 0 from (AddSubgroup.mem_inf.1 m).2, neg_zero]
      rw [nN] at hSumNegEqZero
      obtain ⟨y, q⟩ := groupCohomology.exists_div_of_norm_eq_one s (x := u (-x)) ((algebraMap L K).injective
        ((congrArg u hSumNegEqZero).trans (map_one (algebraMap L K)).symm))
      obtain ⟨y, q⟩ : ∃ y : AdditiveUnits K, galoisAct2 σ y - y = x := ⟨.ofMul y, by
        rw [← neg_inj, neg_sub]; exact ext_of_u_eq ((u_sub (.ofMul y) (galoisAct2 σ (.ofMul y))).trans q)⟩
      obtain ⟨e, t⟩ := hExistsDescent Sᶜ y (mem_of_eq_mem q (AddSubgroup.mem_inf.1 m).1)
      obtain ⟨z, j⟩ := a2 e
      exact ⟨y - up K z, fun w v => by
        rw [map_sub, (r w fun i => v (s2 i)).2, j _ fun i => v (hASubsetS i), t w v fun i => v (s2 i), sub_self],
        show (ρ σ - 1) (y - up K z) = x by rw [map_sub, fx, sub_zero]; exact q⟩
  have H2 : ∀ x, (ρ σ - 1) x ∈ W ⊓ U (down2 L ⁻¹' S) → ∃ e ∈ U (down2 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker, ∃ y,
      x - e - (∑ g, ρ g) y ∈ W ⊓ U (down2 L ⁻¹' S) := fun x m => by
      obtain ⟨z, q⟩ := hCoordinateDependence x (cyc W hKSpec x m.1)
      obtain ⟨e, t⟩ := hExistsDescent S x m.2
      obtain ⟨y, j⟩ := exists_prescribed_orders s1 (fun v => if v ∈ R then 0 else e v - ord2 v z) k
      have hMappedY := map_mem_congruence_preimage (algebraMap L K) (show y ∈ V R k from fun v i => (j v (s2 i)).2 (if_pos i) v rfl)
      obtain ⟨_, i, z₃, hThirdMem, i0⟩ := AddSubgroup.mem_sup.1 (hAllMemT (z + y))
      obtain ⟨z₁, hFirstMem, _, ⟨z₂, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 i
      refine ⟨up K z₁, ⟨fun w v => (order_map_eq_zero_iff _ w _).2 (hFirstMem _ v), fx z₁⟩, z₂, ?_⟩
      rw [nN, sub_sub, ← map_add, eq_sub_of_add_eq i0, map_sub, map_add,
        show x - (up K z + up K y - up K z₃) = up K z₃ - (up K z - x + up K y) by abel]
      refine sub_mem (AddSubgroup.mem_comap.1 hThirdMem) ⟨W.add_mem q (hWidthBound hMappedY), fun w v => (em (down2 L w ∈ R)).elim (hComparison (add_mem q (hWidthBound hMappedY)) w) fun i => ?_⟩
      rw [map_add, map_sub, (r w i).2, (r w i).2, t w v i, (j _ v).1, if_neg i]
      ring
  have key : finrank ℤ ↥(U (down2 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (down2 L ⁻¹' S))) ≤
      l * finrank ℤ ↥(U (down2 L ⁻¹' S)ᶜ ⊓ (ρ σ - 1).ker ⊓ (W ⊓ U (down2 L ⁻¹' S))) := finrank_inter_le p (D := ρ σ - 1) (N := ∑ g, ρ g) (E := U (down2 L ⁻¹' S)ᶜ) (V := W ⊓ U (down2 L ⁻¹' S)) (by
    rw [sub_add_cancel, ← IsCyclic.image_range_orderOf s, Finset.sum_image (by simpa using pow_injOn_Iio_orderOf), o]
    exact Finset.sum_congr rfl fun i _ => map_pow _ _ _) (by
    rw [mul_sub, mul_one, Finset.sum_mul, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ => (map_mul ρ _ _).symm)
    (by rintro _ ⟨x, m, rfl⟩; exact AddSubgroup.sub_mem _ (galois_preserves_unit_subgroup (R := Sᶜ) σ m) m)
    (fun x m => AddSubgroup.mem_inf.2 ⟨sub_mem (hKSpec σ x m.1) m.1, sub_mem (galois_preserves_unit_subgroup σ m.2) m.2⟩) H1 H2
    fun z => (e2 k).1 (Nat.eq_zero_of_zero_dvd (z ▸ AddSubgroup.index_dvd_of_le (sup_le_sup_left le _)))
  obtain ⟨u1, hComplexCase⟩ := unit_group_finite_rank_totally_complex L
  obtain ⟨f1, f2⟩ := finrank_map_add_ker (H := U .univ) (up (L := L) K)
  have := (finite_finrank_le (inf_le_left : U (down2 L ⁻¹' S)ᶜ ⊓ (W ⊓ U (down2 L ⁻¹' S)) ≤ _)).1
  have hIndexBound := ((e2 k).2.ge.trans (finite_finrank_le (inf_le_inf_left _ le)).2).trans (key.trans (Nat.mul_le_mul_left l ((finite_finrank_le (K := (U .univ).map (up K))
    fun x m => by
      obtain ⟨z, q⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (u x)).2 fun g => congrArg u (sub_eq_zero.1
        (cyc ⊥ (fun g x q => (congrArg _ q).trans (map_zero _)) x m.1.2 g))
      obtain ⟨y, rfl⟩ : ∃ y : AdditiveUnits L, up K y = x := ⟨mk z fun i => coe_ne_zero3 x (by rw [← q, i, map_zero]), ext_of_u_eq q⟩
      refine ⟨y, fun v _ => ?_, rfl⟩
      obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) v
      exact (order_map_eq_zero_iff _ w _).1 ((em _).elim (m.2.2 w) (m.1.1 w))).2.trans (Nat.le.intro f2))))
  have hTotallyComplexBound := (unit_group_finite_rank_totally_complex K).2 (isTotallyComplex_of_algebra L K)
  rw [← finrank_mul_finrank ℚ L K, d, ← hComplexCase ‹_›] at hTotallyComplexBound
  nlinarith [p.two_le]

omit [IsGalois L K]
variable (l) in
abbrev multiples2 : AddSubgroup (AdditiveUnits L) := (nsmulAddMonoidHom l).range
variable (l) in
def SubFamily (a : AdditiveUnits L) (v : Place2 L) : Prop := ∃ c, placeValuation v (u (a - l • c) - 1) < placeValuation v l ^ l
theorem exists_divisor_subgroup_separating_kummer [IsTotallyComplex L] (p : l.Prime) {ζ : L} (z : IsPrimitiveRoot ζ l) {a : AdditiveUnits L} (n : a ∉ multiples2 l) (f : R.Finite)
    (r : ∀ v ∉ R, SubFamily l a v ∨ placeValuation v l = 1 ∧ ord2 v a = 0) : ∃ (k : ℕ) (H : AddSubgroup (Divisor4 L)), V R k ⊔ multiples2 l ≤ H.comap coordWeight ∧
      (∀ d, l • d ∈ H) ∧ (∀ v, v ∈ R ∨ SubFamily l a v → .single v 1 ∈ H) ∧ ∃ v, .single v 1 ∉ H := by
  have n' : ∀ b, b ^ l ≠ u a := fun b e => n ⟨mk b fun i => coe_ne_zero3 a (by rw [← e, i, zero_pow p.ne_zero]), ext_of_u_eq ((u_nsmul _ _).trans e)⟩
  have i := X_pow_sub_C_irreducible_of_prime p n'
  have z' : (primitiveRoots l L).Nonempty := ⟨ζ, (mem_primitiveRoots p.pos).2 z⟩
  have := Fact.mk p
  obtain ⟨K, _, _, _, _, d, α, e⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra L K) (_ : IsGalois L K), finrank L K = l ∧
      ∃ α : K, α ^ l = algebraMap L K (u a) := ⟨(Polynomial.X ^ l - Polynomial.C (u a)).SplittingField, _, .of_module_finite L _, _,
    isGalois_of_isSplittingField_X_pow_sub_C z' i _, finrank_of_isSplittingField_X_pow_sub_C z' i _, _, rootOfSplitsXPowSubC_pow _ _⟩
  have c := (IsGalois.card_aut_eq_finrank L K).trans d
  have α0 : α ≠ 0 := fun q => coe_ne_zero3 (up K a) (e.symm.trans (by rw [q, zero_pow p.ne_zero]))
  have η : ∀ g : Gal(K/L), (α / g α) ^ l = 1 ∧ (g ≠ 1 → α / g α ≠ 1) := fun g => ⟨by
    rw [div_pow, ← map_pow, e, g.commutes, div_self ((map_ne_zero _).2 (coe_ne_zero3 a))], fun q t => by
    obtain ⟨b, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := L) α).2 (all (fun _ => mem_zpowers_of_prime_card c q) rfl
      fun h j => (congrArg g j).trans (eq_of_div_eq_one t).symm)
    exact n' b ((algebraMap L K).injective ((map_pow _ _ _).trans e))⟩
  have sp : ∀ w : Place2 K, SubFamily l a (down2 L w) → Frame2 L w := fun w ⟨b, q⟩ g t => by_contra fun j => by
    obtain ⟨m, m0, h, -⟩ := exists_ramification_index4 (algebraMap L K) w
    have q := pow_lt_pow_left₀ q zero_le' m0
    rw [← map_pow _ _ l, ← h, ← h, map_sub, map_one, u_sub, map_div₀, ← e, u_nsmul, map_pow, ← div_pow, map_pow, map_natCast, map_pow] at q
    obtain ⟨i, -, x, -⟩ := exists_root_close _ (z.map_of_injective (algebraMap L K).injective) p.pos q
    have hEvalInv : ∀ y, placeValuation w (g y) = placeValuation w y := fun y => ((galois_action_unramified w g).1 y).trans (congrArg (placeValuation · y) t)
    have y := Valuation.map_sub_lt _ x ((hEvalInv _).trans_lt x)
    rw [map_sub g, map_pow g, g.commutes, sub_sub_sub_cancel_right, show ∀ s : L, α / algebraMap L K s - g (α / algebraMap L K s) =
      (α / g α - 1) * g (α / algebraMap L K s) from fun s => by
        rw [map_div₀, g.commutes, sub_mul, one_mul, div_mul_div_cancel₀ ((map_ne_zero g).2 α0)], map_mul, hEvalInv,
      eq_one_of_pow_eq_one2 _ p.ne_zero (eq_one_of_sub_one_lt _ (q.trans_le (pow_le_one' (natCast_le_one8 _ l) l))), mul_one] at y
    exact y.not_ge (le_sub_one_of_root _ p.ne_zero (η g).1 ((η g).2 j))
  obtain ⟨k, H, h1, h2, h3, h4, h5⟩ := bounds_pull p d f fun w m => (em (Frame2 L w)).elim Frame2.isJacobianMinor fun q => by
    obtain ⟨r1, r2⟩ := (r _ m).resolve_left fun j => q (sp w j)
    obtain ⟨g, t⟩ := not_forall.1 q
    have hEvalInv : ∀ (h : Gal(K/L)) y, placeValuation w (h y) = placeValuation w y := all (fun _ => mem_zpowers_of_prime_card c (Classical.not_imp.1 t).2)
      (fun _ => rfl) fun h j y => (((galois_action_unramified w g).1 _).trans (congrArg (placeValuation · _) (Classical.not_imp.1 t).1)).trans (j y)
    have v1 := eq_one_of_pow_eq_one2 (placeValuation w) p.ne_zero ((congrArg _ e).trans (ord_eq_zero_iff.1 ((order_map_eq_zero_iff _ w a).2 r2)))
    obtain ⟨π, o⟩ := exists_prescribed_orders (Set.finite_singleton w) 1 0
    obtain ⟨j, o'⟩ : ∃ j, ¬ placeValuation w (algebraMap L K (Algebra.trace L K (u π / α ^ j))) < placeValuation w (u π) := not_forall.1 fun x => by
      have := (placeValuation w).map_sum_lt (s := Finset.range l) (f := fun j => algebraMap L K (Algebra.trace L K (u π / α ^ j)) * α ^ j)
        (evalCoeffs_ne_zero (coe_ne_zero3 π)) fun j _ => by rw [map_mul, map_pow, v1, one_pow, mul_one]; exact x j
      simp only [trace_eq_sum_automorphisms, Finset.sum_mul, map_div₀, map_pow, div_mul_eq_mul_div, mul_div_assoc, ← div_pow] at this
      rw [Finset.sum_comm, Finset.sum_eq_single 1 (fun h _ y => by
        rw [← Finset.mul_sum, (mul_eq_zero.1 ((geom_sum_mul _ l).trans (sub_eq_zero.2 (η h).1))).resolve_right
          (sub_ne_zero.2 ((η h).2 y)), mul_zero]) (by simp)] at this
      obtain ⟨m, -, h, -⟩ := exists_ramification_index4 (algebraMap L K) w
      have := (congrArg _ (map_natCast _ l).symm).trans ((h l).trans ((congrArg (· ^ m) r1).trans (one_pow m)))
      simp_all
    have hTraceEq := (not_lt.1 o').antisymm (by
      rw [trace_eq_sum_automorphisms]
      exact Valuation.map_sum_le _ fun h _ => by rw [hEvalInv, map_div₀, map_pow, v1, one_pow, div_one])
    exact isJacobianMinor (x := mk _ fun y => evalCoeffs_ne_zero (coe_ne_zero3 π) (hTraceEq.trans (by rw [y, map_zero, map_zero]))) (valuation_eq_iff2.2 (hTraceEq.symm.trans (valuation_eq_iff2.1 (o w rfl).1)))
  have hGenComap := fun d => gen (H := H.comap (nsmulAddMonoidHom l)) (d := d) fun v _ => h2 v
  refine ⟨k, H, sup_le h1 (by rintro _ ⟨x, rfl⟩; exact mem_of_eq_mem (H := H) (map_nsmul coordWeight l x) (hGenComap _)), hGenComap,
    fun v q => q.elim (h3 v) fun q => ?_, h5⟩
  obtain ⟨w, rfl⟩ := exists_place_above4 (algebraMap L K) v
  exact h4 w (sp w q)

end PureShimura2.PairingBoxLowerBound
