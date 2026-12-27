import Proofs.Combinatorics.GNRSStripGates
import Proofs.Combinatorics.GNRSStripBand

/-!
# Realizing the two-bank collar

On each bank six disjoint vertical spokes cross six disjoint
horizontal layers. Use the inside end of the first edge on each
spoke as the unique inward neighbor at its designated gate. No
other gate edge is needed by the separator argument.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {m : ℕ} {g n : Fin m → V} {X : SimpleGraph V}
    {I J D : Set V} {L A B : List V}

/-- The inside parts of the spokes omit the gate itself. -/
structure Rungs (X : SimpleGraph V) (I J : Set V) (g : Fin m → V) where
  row : Fin 6 → Set V
  bar : Fin 6 → Set V
  pin : Fin 6 → Fin m
  next : Fin 6 → V
  inside : ∀ i, row i ⊆ J \ I
  inner : ∀ j, bar j ⊆ J \ I
  head : ∀ j, next j ∈ bar j
  edge : ∀ j, X.Adj (g (pin j)) (next j)
  one : Function.Injective pin
  rows : ∀ i, (X.induce (row i)).Connected
  bars : ∀ j, (X.induce (bar j)).Connected
  apart : ∀ i j, i ≠ j → Disjoint (row i) (row j)
  dis : ∀ i j, i ≠ j → Disjoint (bar i) (bar j)
  meet : ∀ i j, (row i ∩ bar j).Nonempty

namespace Rungs
variable (P Q : Rungs X I J g)

theorem merge (sep : ∀ i j, P.pin i ≠ Q.pin j) :
    ∃ n : Fin m → V, (∀ i, n (P.pin i) = P.next i) ∧
      (∀ j, n (Q.pin j) = Q.next j) := by
  have choose (z : Fin m) :
      ∃ v : V, (∀ i, P.pin i = z → v = P.next i) ∧
        (∀ j, Q.pin j = z → v = Q.next j) := by
    by_cases hp : ∃ i, P.pin i = z
    · obtain ⟨i,rfl⟩ := hp
      exact ⟨P.next i,fun j h => congrArg _ (P.one h).symm,
        fun j h => (sep i j h.symm).elim⟩
    by_cases hq : ∃ j, Q.pin j = z
    · obtain ⟨j,rfl⟩ := hq
      exact ⟨Q.next j,fun i h => (sep i j h).elim,fun i h => congrArg _ (Q.one h).symm⟩
    exact ⟨g z,fun i h => (hp ⟨i,h⟩).elim,fun j h => (hq ⟨j,h⟩).elim⟩
  choose n p q using choose
  exact ⟨n,fun i => p _ i rfl,fun j => q _ j rfl⟩

def layers (t : Ports L g) (nd : L.Nodup) (off : Disjoint (nodes L) J)
    (pins : ∀ i, n (P.pin i) = P.next i) :
    Route.Layers (gateGraph X (J \ I) g n) (Set.range L.get) 6 where
  layer := P.row
  spoke j := insert (g (P.pin j)) (P.bar j)
  layers i := gate_conn (P.inside i) (P.rows i)
  spokes j := insert_connected (gate_conn (P.inner j) (P.bars j)) (P.head j)
    ⟨P.edge j,.inr (.inl ⟨P.pin j,rfl,(pins j).symm,P.inner j (P.head j)⟩)⟩
  separate := P.apart
  different i j ne := by
    apply Set.disjoint_left.mpr
    rintro x (rfl|a) (u|b)
    · exact ne (P.one (t.inj nd u))
    · exact t.outside off _ (P.inner j b).1
    · exact t.outside off _ (P.inner i (u ▸ a)).1
    exact Set.disjoint_left.mp (P.dis i j ne) a b
  starts j := ⟨_,.inl rfl,P.pin j |> t.pos,t.matchPin _⟩
  meet i j := by
    obtain ⟨x,u,v⟩ := P.meet i j
    exact ⟨x,u,.inr v⟩

end Rungs

/-- A graph cut off at both active banks. Its only nontrivial
components live inside D. -/
theorem make_collar [Finite V] (t : Ports (A ++ B) g) (nd : (A ++ B).Nodup)
    (P Q : Rungs X I J g) (sep : ∀ i j, P.pin i ≠ Q.pin j)
    (first : Frontier X I A B) (second : Frontier X I B A)
    (left : ∀ i, Barrier X I A (P.row i))
    (right : ∀ i, Barrier X I B (Q.row i))
    (deep : I ⊆ J) (inside : J ⊆ D) (stay : ∀ ⦃x y⦄, X.Adj x y → y ∈ D)
    (off : Disjoint (nodes (A ++ B)) J) (cover : D \ nodes (A ++ B) ⊆ J) :
    ∃ H, Nonempty (Collar X H I J (A ++ B).get g) := by
  obtain ⟨n,u,v⟩ := P.merge Q sep
  let H := gateGraph X (J \ I) g n
  have away : ∀ ⦃x y⦄, H.Adj x y → x ∉ I := fun _ _ => gate_away deep (t.outside off)
  refine ⟨H,⟨first.band second nd (gate_le _ _ _ _) away,t.gates X I n nd off,?_⟩⟩
  apply two_banks (P.layers t nd off u) (Q.layers t nd off v)
  intro i j C conn hit disL disR x hx
  have l := (left i).stop conn disL hit
  have r := (right j).stop conn disR hit
  obtain ⟨z,hz,m⟩ := hit
  have dx := propagate conn hz (inside (deep m)) (fun _ _ _ _ e _ => stay e) hx
  refine cover ⟨dx,?_⟩
  rw [nodes_append]
  exact fun h => h.elim (Set.disjoint_left.mp l hx) (Set.disjoint_left.mp r hx)

#print axioms Rungs
#print axioms Rungs.merge
#print axioms Rungs.layers
#print axioms make_collar
end GNRS.Strip
