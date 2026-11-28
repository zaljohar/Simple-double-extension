import DEST.UniversalCollectionRank
import DEST.SetCompactness

set_option autoImplicit false
set_option maxHeartbeats 0
namespace DESTUC
open FirstOrder DESTReference DESTStrength

def fragmentTheory (qs : List Unary) : DESTSet.language.Theory :=
  DESTSet.embed '' {p | DESTUC.Fragment qs p}

/-- Conditional ordinary first-order model existence, as distinct from the
syntactic consistency conclusion.  The rank-frame existence proof is not
provided by this theorem. -/
theorem model_of_rank_frames (h : RankFramesExist) :
    ∃ (X : Type) (m r : X → X → Prop), Nonempty X ∧ DESTUC.Theory m r := by
  have hdir : Directed (· ⊆ ·) fragmentTheory := by
    intro qs ts
    refine ⟨qs ++ ts, ?_, ?_⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p,fragment_mono (fun q hq => List.mem_append.mpr (Or.inl hq)) hp,rfl⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨p,fragment_mono (fun q hq => List.mem_append.mpr (Or.inr hq)) hp,rfl⟩
  have hsat := (Language.Theory.isSatisfiable_directed_union_iff hdir).mpr (fun qs => by
    obtain ⟨X,R,hX,ord,⟨K⟩⟩ := h qs
    letI : Countable X := hX
    letI : LinearOrder R := ord
    letI : Nonempty X := ⟨K.universal⟩
    obtain ⟨r,hr,_⟩ := K.fragment_model
    let : DESTSet.language.Structure X := DESTSet.structureOn K.m r
    have : X ⊨ fragmentTheory qs := by
      constructor
      rintro _ ⟨p,hp,rfl⟩
      apply (DESTSet.embed_correct X p).mpr
      change p.eval K.m r Fin.elim0
      exact hr p hp
    exact Language.Theory.Model.isSatisfiable X)
  let Y := hsat.some
  refine ⟨Y,DESTSet.membership₁ Y,DESTSet.membership₂ Y,inferInstance,?_⟩
  apply (satisfies_iff_theory _ _).mp
  intro p hp
  obtain ⟨qs,hqs⟩ := axiom_in_fragment hp
  apply (DESTSet.embed_correct Y p).mp
  apply Language.Theory.realize_sentence_of_mem (⋃ qs, fragmentTheory qs)
  exact Set.mem_iUnion.mpr ⟨qs,p,hqs,rfl⟩

end DESTUC
