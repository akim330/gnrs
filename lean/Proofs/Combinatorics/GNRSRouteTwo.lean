import Proofs.Combinatorics.GNRSRouteAugment

/-!
# Two spare arms for a transaction

An augmentation enlarges the label type by one. Forgetting the new
label takes each subsequent slide to either a slide or equality.
Both new arms can therefore be found simultaneously while the original
labelled hooks undergo only one-arm changes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route.Rack
open SimpleGraph Set Disc List

variable {V ι : Type*} {G : SimpleGraph V} {S Y : Set V} {r : ι → V}
  {P Q : Rack G S Y r} {x : V}

/-- Add a single label for the extra path. -/
def extra (r : ι → V) (x : V) : Option ι → V
  | none => x
  | some i => r i

def insert (P : Rack G S Y r) (a : Arm G S Y x) (f : nodes a.path ⊆ P.free) :
    Rack G S Y (extra r x) where
  arm
    | none => a
    | some i => P.arm i
  apart := by
    rintro (_|i) (_|j) ne
    · exact (ne rfl).elim
    · exact Set.disjoint_left.mpr fun _ h k => f h j k
    · exact Set.disjoint_left.mpr fun _ h k => f k i h
    exact P.apart i j fun e => ne (congrArg some e)

def old (R : Rack G S Y (extra r x)) : Rack G S Y r where
  arm i := R.arm (some i)
  apart i j ne := R.apart (some i) (some j) (fun e => ne (Option.some.inj e))

lemma spare (R : Rack G S Y (extra r x)) :
    nodes (R.arm none).path ⊆ R.old.free :=
  fun _ h i hi => Set.disjoint_left.mp (R.apart none (some i) (by simp)) h hi

lemma forget_slide {R T : Rack G S Y (extra r x)} (h : Slide R T) :
    Moves R.old T.old := by
  obtain ⟨_|i,same,change⟩ := h
  · have e : T.old.arm = R.old.arm := funext fun j => same (some j) (by simp)
    have eq : T.old = R.old := by
      generalize T.old = U at *
      generalize R.old = W at *
      cases U
      cases W
      simp only [Rack.mk.injEq]
      exact e
    rw [eq]
  exact .single ⟨i,fun j ne => same (some j) (fun e => ne (Option.some.inj e)),change⟩

lemma forget {R T : Rack G S Y (extra r x)} (h : Moves R T) :
    Moves R.old T.old := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact ih.trans (forget_slide s)

/-- After moving the old arms, two new arms to distinct targets fit
in their complement. They avoid each other including their ends. -/
theorem twice [Finite ι] (P : Rack G S Y r) (h : Strong G S Y (Nat.card ι + 2)) :
    ∃ Q, Moves P Q ∧ ∃ x ∈ Y, ∃ y ∈ Y, ∃ (a : Arm G S Y x) (b : Arm G S Y y),
      nodes a.path ⊆ Q.free ∧ nodes b.path ⊆ Q.free ∧
        Disjoint (nodes a.path) (nodes b.path) := by
  obtain ⟨U,m,x,hx,a,f⟩ := P.augment
    (fun A B s l r => Nat.le_of_succ_le (h A B s l r))
  let _ := Fintype.ofFinite ι
  have h' : Strong G S Y (Nat.card (Option ι) + 1) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using h
  obtain ⟨R,n,y,hy,b,g⟩ := (U.insert a f).augment h'
  refine ⟨R.old,m.trans (forget n),x,hx,y,hy,R.arm none,b,R.spare,?_,?_⟩
  · exact fun _ k j => g k (some j)
  exact Set.disjoint_left.mpr fun _ k l => g l none k


#print axioms extra
#print axioms insert
#print axioms old
#print axioms spare
#print axioms forget_slide
#print axioms forget
#print axioms twice

end GNRS.Route.Rack
