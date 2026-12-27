import Proofs.Combinatorics.GNRSStripLaunch
import Proofs.Combinatorics.GNRSChannelAnnulusAssign

/-!
# Reading the Menger paths as ordered private reserves

The linkage may be arbitrarily permuted at either end.
Record those index maps explicitly and extract an ordered
subsequence in either orientation by finite Erdős–Szekeres.
-/

noncomputable section
namespace GNRS.Flat.Channel
open SimpleGraph Disc Set

variable {V : Type*} {G H : SimpleGraph V} {A B S T X Y D E K J : Set V}
    {k w : ℕ} {F W R : Fin k → Set V} {u v x y : Fin k → V}


namespace Across

theorem from_link (link : Grid.Linkage H (Set.range u) (Set.range v) k)
    (start : Set.range u ⊆ D) (step : ∀ ⦃a b⦄, H.Adj a b → b ∈ D) (le : H ≤ G) :
    ∃ α β : Fin k → Fin k, ∃ W, Across G D ∅ (u ∘ α) (v ∘ β) W := by
  obtain ⟨a,b,p,test,apart⟩ := link
  choose α left using fun i => (show ∃ j, u j = a i from (test i).1)
  choose β right using fun i => (show ∃ j, v j = b i from (test i).2.1)
  let X i := nodes (p i).support
  have source (i) : a i ∈ X i := (p i).start_mem_support
  have conn (i) : (H.induce (X i)).Connected :=
    chain_connected (p i).isChain_adj_support (List.ne_nil_of_mem (source i))
  refine ⟨α,β,X,?_,fun i => (conn i).mono (fun _ _ e => le e),?_,?_,
    fun _ _ _ bad => bad.elim,fun i j ne => Set.disjoint_left.mpr (fun z => apart i j ne z)⟩
  · intro i z hz
    exact propagate (P := fun t => t ∈ D) (conn i) (source i) (start (test i).1)
      (fun _ _ _ _ e _ => step e) hz
  · intro i
    rw [Function.comp_apply,left]
    exact source i
  intro i
  rw [Function.comp_apply,right]
  exact (p i).end_mem_support

theorem pick (h : Across G S E u v W) {α : Fin w → Fin k} (inj : Function.Injective α) :
    Across G S E (u ∘ α) (v ∘ α) (W ∘ α) :=
  ⟨fun _ => h.sub _,fun _ => h.conn _,fun _ => h.first _,fun _ => h.last _,
    fun _ => h.clean _,fun _ _ ne => h.apart _ _ (inj.ne ne)⟩

variable {n n' : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    {r : Fin n → V} {t : Fin n' → V}

/-- No assumption on cyclic alignment is needed before narrowing. -/
theorem ordered (h : Across G S E (r ∘ f) (t ∘ g) W) (o : Fin n) (b : Fin n')
    (hw : 0 < w) (wide : (w-1)*(w-1) < k) :
    ∃ α : Fin w → Fin k, ∃ rev, StrictMono (Bend.clock o ∘ (f ∘ α)) ∧
      Sorted b (g ∘ α) rev ∧ Across G S E (r ∘ (f ∘ α)) (t ∘ (g ∘ α)) (W ∘ α) := by
  have fi : Function.Injective f := fun _ _ e => h.left_inj (congrArg r e)
  have gi : Function.Injective g := fun _ _ e => h.right_inj (congrArg t e)
  obtain ⟨α,l,j⟩|⟨α,l,j⟩ := Bend.finite_es (Bend.clock o ∘ f) (Bend.clock b ∘ g)
    ((Bend.clock_injective _).comp fi) ((Bend.clock_injective _).comp gi) hw hw
    (by rw [Fintype.card_fin]; exact wide)
  · exact ⟨α,false,l,j,h.pick (fun _ _ e => l.injective (congrArg (Bend.clock o ∘ f) e))⟩
  exact ⟨α,true,l,j,h.pick (fun _ _ e => l.injective (congrArg (Bend.clock o ∘ f) e))⟩

#print axioms from_link
#print axioms pick
#print axioms ordered
end Across
end GNRS.Flat.Channel
