import MLEST.Transfer
import Mathlib.Tactic.DeriveCountable

noncomputable section

namespace MLEST

deriving instance Countable for Term
deriving instance Countable for Formula

theorem countable_of_enum {A : Type} (e : Enumeration A) : Countable A := by
  classical
  let f : A → Nat := fun a => Nat.find (e.covers a)
  apply Function.Injective.countable (f := f)
  intro a b hab
  have ha : e.get (f a) = some a := Nat.find_spec (e.covers a)
  have hb : e.get (f b) = some b := Nat.find_spec (e.covers b)
  rw [hab,hb] at ha
  exact Option.some.inj ha.symm

noncomputable def definableEnumeration {A : Type} [Countable A] (m : Membership A) (n : Nat) :
    Enumeration {s : Set A // s ∈ DefFamily m n} := by
  let E := (Base.enumerationOfCountable (Formula A)).restrict (fun p => p.belowLevel n)
  let f : {p : Formula A // p.belowLevel n} → {s : Set A // s ∈ DefFamily m n} :=
    fun p => ⟨{y | p.val.sat m y},⟨p.val,p.property,fun _ => Iff.rfl⟩⟩
  apply E.image f
  rintro ⟨s,p,hp,hs⟩
  refine ⟨⟨p,hp⟩,?_⟩
  apply Subtype.ext
  exact Set.ext hs

end MLEST
