import Proofs.Combinatorics.GNRSDepthPassage

/-!
# Assigning the survivors to separate holes

An assignment divides a society among its active holes after
paying for a specified set of exceptional vertices. The new
graphs are restrictions of the residual edge set.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
variable {S T S' K C E Y Z : Set V}
  {R R' R'' H : Set (List V)} {D : Set (List V)}
  {G F P : SimpleGraph V} {d e g n k : ℕ} {L M : List V} {x y : V}
namespace Surface

variable {B : Fin n → Set V} {f : Fin n → List V}

/-- A single residual society may be distributed among several
holes without deleting any further edges between surviving sites. -/
structure Assignment (S K : Set V) (G : SimpleGraph V) (f : Fin n → List V)
    (Y : Set V) (B : Fin n → Set V) : Prop where
  paid : Y ⊆ K
  sub : ∀ i, B i ⊆ K
  cover : ∀ x ∈ K \ Y, ∃ i, x ∈ B i
  apart : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  meet : ∀ i, S ∩ B i = nodes (f i)
  orders : Perimeters f
  together : ∀ x ∈ K \ Y, ∀ y ∈ K \ Y, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i

namespace Assignment

/-- Only old edges between unpaid vertices of a cell are kept. -/
def graph (G : SimpleGraph V) (Y : Set V) (B : Fin n → Set V) (i : Fin n) :=
  Steiner.internal G (B i \ Y)

theorem edge (asgn : Assignment S K G f Y B)
    (u : x ∈ K \ Y) (v : y ∈ K \ Y) (e : G.Adj x y) :
    ∃ i, x ∈ B i ∧ y ∈ B i ∧ (graph G Y B i).Adj x y := by
  obtain ⟨i,a,b⟩ := asgn.together x u y v e
  exact ⟨i,a,b,e,⟨a,u.2⟩,⟨b,v.2⟩⟩

theorem single (G : SimpleGraph V) (w : Window S K {L} H) (nd : L.Nodup) (len : 3 ≤ L.length) :
    Assignment S K G (fun _ : Fin 1 => L) ∅ (fun _ => K) := by
  refine ⟨Set.empty_subset _,fun _ => Set.Subset.rfl,fun _ m => ⟨0,m.1⟩,
    fun _ _ h => (h (Subsingleton.elim _ _)).elim,fun _ => w.meet.trans exposed_one,
    ⟨fun _ => nd,fun _ => len,fun _ _ _ _ _ => Subsingleton.elim _ _⟩,
    fun _ m _ t _ => ⟨0,m.1,t.1⟩⟩

def both {α : Type u} (a b : α) (i : Fin 2) := if i = 0 then a else b

theorem range_one {α : Type u} (a : α) : Set.range (fun _ : Fin 1 => a) = {a} := by
  ext
  simp

theorem range_two {α : Type u} (a b : α) : Set.range (both a b) = {a,b} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [both]
  rintro (rfl|h)
  · exact ⟨0,rfl⟩
  exact ⟨1,(show x = b from h).symm⟩

theorem separate (sep : Strip.Separate L M) : Perimeters (both L M) := by
  constructor
  · intro i
    fin_cases i
    · exact sep.first
    exact sep.second
  · intro i
    fin_cases i
    · exact sep.long
    exact sep.tall
  intro i j x m p
  fin_cases i <;> fin_cases j
  · rfl
  · exact (Set.disjoint_left.mp sep.apart m p).elim
  · exact (Set.disjoint_left.mp sep.apart p m).elim
  rfl

theorem binary {A C : Set V} (sep : Strip.Separate L M)
    (paid : Y ⊆ K) (a : A ⊆ K) (c : C ⊆ K) (cover : K \ Y ⊆ A ∪ C)
    (off : Disjoint A C) (left : S ∩ A = nodes L) (right : S ∩ C = nodes M)
    (steps : ∀ x ∈ K \ Y, ∀ y ∈ K \ Y, G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ C ∧ y ∈ C)) :
    Assignment S K G (both L M) Y (both A C) := by
  refine ⟨paid,?_,?_,?_,?_,separate sep,?_⟩
  · intro i
    fin_cases i
    · exact a
    exact c
  · intro x hx
    exact (cover hx).elim (fun m => ⟨0,m⟩) (fun m => ⟨1,m⟩)
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact off
    · exact off.symm
    exact (ne rfl).elim
  · intro i
    fin_cases i
    · exact left
    exact right
  intro x u y v e
  exact (steps x u y v e).elim (fun m => ⟨0,m⟩) (fun m => ⟨1,m⟩)

#print axioms Assignment
#print axioms graph
#print axioms edge
#print axioms single
#print axioms both
#print axioms range_one
#print axioms range_two
#print axioms separate
#print axioms binary

end Assignment
end Surface
end GNRS.Depth
