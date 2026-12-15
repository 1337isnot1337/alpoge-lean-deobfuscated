/- Reading edition
Equips a fraction ring alias with field and fraction ring instances and defines its scalar
algebra by composing the canonical algebra maps.
-/

module
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace ArithmeticCore.HeightUnderFieldExtension



def FractionRingAlias (A : Type) [CommRing A] : Type := FractionRing A

variable (k A : Type) [CommRing k] [CommRing A] [IsDomain A] [Algebra k A]

noncomputable instance : Field (FractionRingAlias A) := inferInstanceAs (Field (FractionRing A))

noncomputable instance : Algebra A (FractionRingAlias A) := inferInstanceAs (Algebra A (FractionRing A))

instance : IsFractionRing A (FractionRingAlias A) := inferInstanceAs (IsFractionRing A (FractionRing A))

noncomputable abbrev FractionRingAlias.scalarAlgebra : Algebra k (FractionRingAlias A) :=
  ((algebraMap A (FractionRingAlias A)).comp (algebraMap k A)).toAlgebra

end ArithmeticCore.HeightUnderFieldExtension
