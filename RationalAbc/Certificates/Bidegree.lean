import RationalAbc.Auxiliary.Calculus

/-!
# Slot degrees in the Witt expansion

Project 11, P.M26744. Expand Q(x + η) and keep track of the degree
in a fixed slot l. The coefficient of ηᴵ is a polynomial in x. For
every term xᵃ of that coefficient, the degree in slot l is the sum
of the two contributions from a and I.

The filtration below imposes equality in each slot. Applied to a
monomial xᵇ, it says the combined degree is exactly the degree of b.
This is the degree calculation behind the loss under differentiation.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Certificates

-- Project 11 · P.M26744 · lines 10–50
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem slotDegree_add (a b : WittMultiIndex dep) : slotDegree p (a + b) = slotDegree p a + slotDegree p b :=
  funext fun _ => map_add _ a b

theorem slotDegree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 :=
  funext fun _ => map_zero _

theorem slotDegree_variable (v : WittCoordIdx dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  Monomial.weight_variable _ v

-- The outer exponent I records the increment and the inner exponent a records x.
variable (p dep K) in
def jointDegree (l : ι) : Filtration (WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((slotDegree p a l + slotDegree p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [Monomial.index_of_mem_C ha, slotDegree_zero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    -- The coefficient of a product is a convolution in the outer indices.
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', slotDegree_add, slotDegree_add]
    simp only [Pi.add_apply]
    push_cast
    ring

-- Project 11 · P.M26744 · lines 52–88
theorem monomial_mem_jointDegree (l : ι) (I a : WittMultiIndex dep) (c : K) :
    (monomial I (monomial a c) : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) ∈
      (jointDegree p dep K l).F (slotDegree p a l + slotDegree p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

-- Both summands of the Witt addition law have the same degree bound.
theorem expand_X_mem (l : ι) (v : WittCoordIdx dep) :
    expandAtSum p dep K (X v) ∈ (jointDegree p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have hWeight : ∀ t : WittCoordIdx dep, ((slotDegree p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [slotDegree_variable]
    split_ifs <;> simp
  -- Here the variable is in the coefficient ring.
  have hw : DegreeBound (jointDegree p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : WittCoordinatePolynomial K dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep)
        (wittVariables p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_mem_jointDegree (p := p) l 0 (Finsupp.single (Coord.index _ i hi') 1) (1 : K)
    rw [slotDegree_zero, Pi.zero_apply, add_zero, hWeight] at h
    rw [WittVector.map_coeff, Coord.coeff_lt_depth hi']
    exact h
  -- Here it is an outer variable.
  have he : DegreeBound (jointDegree p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (wittVariables p dep (WittCoordinatePolynomial K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_mem_jointDegree (p := p) l (Finsupp.single (Coord.index _ i hi') 1) 0 (1 : K)
    rw [slotDegree_zero, Pi.zero_apply, zero_add, hWeight] at h
    rw [Coord.coeff_lt_depth hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [Auxiliary.expand_X]
  convert h using 2
  split_ifs <;> simp

-- Project 11 · P.M26744 · lines 90–107
-- Expand a single monomial using the integer filtration on the two sets of variables.
theorem expand_monomial_mem (l : ι) (b : WittMultiIndex dep) (c : K) :
    expandAtSum p dep K (monomial b c) ∈ (jointDegree p dep K l).F (slotDegree p b l) := by
  have hC : ∀ c : K,
      algebraMap K (WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep) c ∈
        (jointDegree p dep K l).F 0 := fun c => by
    have h := monomial_mem_jointDegree (p := p) l (0 : WittMultiIndex dep) 0 c
    rw [slotDegree_zero] at h
    exact h
  rw [aeval_unique (expandAtSum p dep K)]
  refine Filtration.aeval_of_equal_weight _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => expand_X_mem l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact weight_cast b

-- Choose a source term before fixing l, so the same b works in every slot.
theorem support_expand_coeff {I a : WittMultiIndex dep} {Q : WittCoordinatePolynomial K dep}
    (ha : a ∈ ((expandAtSum p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (expand_monomial_mem l b _ I a hab).symm

end RationalAbcReading.Certificates
