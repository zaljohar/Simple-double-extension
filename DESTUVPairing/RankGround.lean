import DESTUVPairing.ReflectingIntervals
import DESTUVPairing.SelectedUltraproduct

set_option autoImplicit false
set_option maxHeartbeats 0

namespace DESTUVPairing.TaggedHierarchy

open Filter FirstOrder FirstOrder.Language
open scoped Cardinal

abbrev rankFunctions : Nat → Type
  | 0 => Nat
  | 1 => Unit
  | _ + 2 => Empty

abbrev rankRelations : Nat → Type
  | 0 => Empty
  | 1 => Unit
  | 2 => Bool
  | _ + 3 => Empty

abbrev rankLanguage : Language := ⟨rankFunctions, rankRelations⟩

instance : ∀ n, Countable (rankLanguage.Functions n)
  | 0 => inferInstanceAs (Countable Nat)
  | 1 => inferInstanceAs (Countable Unit)
  | _ + 2 => inferInstanceAs (Countable Empty)

instance : ∀ n, Countable (rankLanguage.Relations n)
  | 0 => inferInstanceAs (Countable Empty)
  | 1 => inferInstanceAs (Countable Unit)
  | 2 => inferInstanceAs (Countable Bool)
  | _ + 3 => inferInstanceAs (Countable Empty)

abbrev Ground := Stage height ⊕ Rank

noncomputable def stageAtom : Stage height :=
  universal height (Ordinal.omega0_pos.trans height_reflects.1)

noncomputable def stageOmega : Stage height := omegaObject height height_reflects.1

noncomputable def stageNatural (n : Nat) : Stage height :=
  natural height height_reflects.1 n

noncomputable def measure : Ground → Rank
  | .inl x => Ordinal.ToType.mk ⟨x.val.rank, x.property.2⟩
  | .inr r => r

noncomputable def namedConstant : Nat → Ground
  | 0 => .inl stageAtom
  | 1 => .inl stageOmega
  | n + 2 => .inl (stageNatural n)

noncomputable def graph : Ground → Ground → Prop
  | .inl x, .inl y => mem x y
  | _, _ => False

def isObject : Ground → Prop
  | .inl _ => True
  | .inr _ => False

noncomputable def rankLE : Ground → Ground → Prop
  | .inr a, .inr b => a ≤ b
  | _, _ => False

noncomputable def groundColor : Ground → Option Nat
  | .inl x =>
    @ite _ (mem x stageOmega) (Classical.propDecidable _)
      (some (Classical.epsilon fun n => stageNatural n = x)) none
  | .inr _ => none

theorem color_of_mem_omega (x : Stage height) {n : Nat}
    (h : groundColor (.inl x) = some n) : stageNatural n = x := by
  classical
  by_cases hm : mem x stageOmega
  · have he : Classical.epsilon (fun n => stageNatural n = x) = n := by
      simpa [groundColor, hm] using h
    rw [← he]
    exact Classical.epsilon_spec ((stage_omega height_reflects.1 x).mp hm)
  · simp [groundColor, hm] at h

theorem color_none_iff (x : Stage height) :
    groundColor (.inl x) = none ↔ ¬ mem x stageOmega := by
  classical
  by_cases h : mem x stageOmega <;> simp [groundColor, h]

noncomputable instance : rankLanguage.Structure Ground where
  funMap := fun {n} => match n with
    | 0 => fun c _ => namedConstant c
    | 1 => fun _ xs => .inr (measure (xs 0))
    | _ + 2 => fun f _ => Empty.elim f
  RelMap := fun {n} => match n with
    | 0 => fun r _ => Empty.elim r
    | 1 => fun _ xs => isObject (xs 0)
    | 2 => fun b xs => if b then graph (xs 0) (xs 1) else rankLE (xs 0) (xs 1)
    | _ + 3 => fun r _ => Empty.elim r

instance : Nonempty Ground := ⟨.inl stageAtom⟩

abbrev Symbol := (n : Nat) × (rankLanguage.sum rankLanguage.skolem₁).Functions n

private theorem rankLanguage_card : rankLanguage.card ≤ ℵ₀ := by
  unfold Language.card
  exact Cardinal.mk_le_aleph0_iff.mpr inferInstance

private instance : Countable Symbol := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact Language.card_functions_sum_skolem₁_le.trans (max_eq_left rankLanguage_card).le

instance : Nonempty Symbol := ⟨⟨0, Sum.inl (0 : Nat)⟩⟩

noncomputable def symbols : Nat → Symbol := Classical.choose (exists_surjective_nat Symbol)

theorem symbols_surjective : Function.Surjective symbols :=
  Classical.choose_spec (exists_surjective_nat Symbol)

noncomputable def runSymbol (k : Nat) (args : List Ground) : Ground :=
  Structure.funMap (symbols k).2 fun i => args[i.val]?.getD (.inl stageAtom)

theorem runSymbol_on_tuple (k : Nat) {n : Nat} {f : (rankLanguage.sum rankLanguage.skolem₁).Functions n}
    (h : symbols k = ⟨n, f⟩) (x : Fin n → Ground) :
    runSymbol k (List.ofFn x) = Structure.funMap f x := by
  unfold runSymbol
  rw [h]
  congr
  funext i
  simp [i.isLt]

noncomputable def setup : RankSelection.Setup Coordinate Rank Ground :=
  ⟨measure, groundColor, Sum.inr, fun _ => rfl, fun _ => rfl,
    .inl stageAtom, namedConstant, runSymbol⟩

noncomputable def initial : RankSelection.State setup :=
  ⟨candidate, candidate_wide, candidate_small, [], by simp⟩

theorem setup_ops (n : Nat) (f : rankLanguage.Functions n) :
    ∃ k, ∀ x : Fin n → Ground, setup.operation k (List.ofFn x) = Structure.funMap f x := by
  obtain ⟨k, hk⟩ := symbols_surjective ⟨n, Sum.inl f⟩
  refine ⟨k, fun x => ?_⟩
  exact runSymbol_on_tuple k hk x

theorem setup_skolem (n : Nat) (φ : rankLanguage.BoundedFormula Empty (n + 1)) :
    ∃ k, ∀ x : Fin n → Ground, setup.operation k (List.ofFn x) =
      Classical.epsilon (fun a => φ.Realize default (Fin.snoc x a)) := by
  obtain ⟨k, hk⟩ := symbols_surjective ⟨n, Sum.inr φ⟩
  refine ⟨k, fun x => ?_⟩
  exact runSymbol_on_tuple k hk x

noncomputable def selected :=
  RankSelection.selectedSubstructure setup initial setup_ops

theorem selected_elementary : selected.IsElementary :=
  RankSelection.selected_isElementary setup initial setup_ops setup_skolem

end DESTUVPairing.TaggedHierarchy
