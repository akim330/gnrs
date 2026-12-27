import Proofs.Combinatorics.GNRSDepthActual

/-!
# Genuine cell edges in the compressed graph

For a new edge in a cell torso, the witnessing connected piece
uses genuine nonexceptional edges of the old cell. Its vertices
were all discarded from the global system as well. Thus the
same piece certifies the edge in the actual ambient torso.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure Set
variable {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}
namespace Surface
variable {d m : ℕ} {L : Fin q → List V} {A : Surface S (Set.range L) d}
  {cell K : Fin q → Set V} {E : Fin q → SimpleGraph V} {i j : Fin q}

namespace System
variable (h : System G Z A cell E) (t : Trimming L cell E K)
local notation "R" => unionCells S K
local notation "H₂" => actual G R Z

variable (ok : Faithful G Z cell E)
include h t ok

theorem discarded (sub : C ⊆ cell i \ K i) (b : Disc.Body (E i) x y C)
    (hx : x ∈ K i) (hy : y ∈ K i) :
    C ⊆ (R ∪ Z)ᶜ ∧ Disc.Body G x y C ∧ x ∉ Z ∧ y ∉ Z := by
  obtain ⟨u,hu,l⟩ := b.left
  obtain ⟨v,hv,r⟩ := b.right
  have left := ok i x (t.sub i hx) u (sub hu).1 l
  have right := ok i y (t.sub i hy) v (sub hv).1 r
  have outside (z : V) (m : z ∈ C) : z ∉ Z :=
    Disc.propagate b.conn hu left.2.2
      (fun a p c q e _ => (ok i a (sub p).1 c (sub q).1 e).2.2) m
  refine ⟨?_,⟨b.conn.mono ?_,⟨u,hu,left.1⟩,⟨v,hv,right.1⟩⟩,left.2.1,right.2.1⟩
  · intro z m
    exact not_or.mpr ⟨fun q => (sub m).2 (h.retained t q (sub m).1),outside z m⟩
  intro a c e
  exact (ok i _ (sub a.property).1 _ (sub c.property).1 e).1

theorem actual_faithful : Faithful H₂ Z K (reduced cell K E) := by
  intro i x hx y hy e
  have u : x ∈ R ∪ Z := .inl (.inr ⟨i,hx⟩)
  have v : y ∈ R ∪ Z := .inl (.inr ⟨i,hy⟩)
  rcases e.2 with m|⟨C,sub,b⟩
  · obtain ⟨f,l,r⟩ := ok i _ (t.sub i hx) _ (t.sub i hy) m
    exact ⟨⟨Disc.torso_edge _ f,u,v⟩,l,r⟩
  obtain ⟨a,g,l,r⟩ := h.discarded t ok sub b hx hy
  exact ⟨⟨⟨e.1,.inr ⟨C,a,g⟩⟩,u,v⟩,l,r⟩

#print axioms discarded
#print axioms actual_faithful

end System
end Surface
end GNRS.Depth
