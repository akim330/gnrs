import Proofs.Combinatorics.GNRSRoundIncidence
import Proofs.Combinatorics.GNRSDiscGlue

/-!
# Counting the directed edges on either side of a circuit

Count an edge in both directions on the chosen side, only in the
forward direction on the circuit itself, and in neither direction
elsewhere. The integral formula below gives twice this count.
It can be added across a cut even when there are extra chords
between vertices of the cutting path.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

/-- One side of an actual circuit inside a connected support.
Other components of the ambient rotation are harmless. -/
structure Sheet (D : Rotation G) (S : Set V) (L : List V) where
  conn : (G.induce S).Connected
  circuit : Circuit G L
  inside : nodes L ⊆ S
  idx : Indexing D L
  sign : ℤ
  unit : sign = 1 ∨ sign = -1

namespace Sheet

variable (C : Sheet D S L)

def face := S ∩ {x | x ∈ L ∨ C.idx.height x = C.sign}

def graph := C.idx.bank C.sign

def count (x y : V) : ℤ := 1 + C.sign*C.idx.color x y + loop L x y

lemma rim (m : x ∈ L) : x ∈ C.face := ⟨C.inside m,.inl m⟩

lemma boundary (h : Depth.Border L x y) : C.graph.Adj x y :=
  ⟨h.elim (fun e => C.circuit.edge e) (fun e => (C.circuit.edge e).symm),.inl h⟩

lemma forward (e : Next L x y) : C.count x y = 2 := by
  simp [count,C.idx.border C.circuit (.inl e),loop,e,e.asymm C.circuit.nd C.circuit.long]

lemma backward (e : Next L y x) : C.count x y = 0 := by
  simp [count,C.idx.border C.circuit (.inr e),loop,e,e.asymm C.circuit.nd C.circuit.long]

lemma level (m : x ∈ S) : x ∈ L ∨ C.idx.height x = 1 ∨ C.idx.height x = -1 := by
  obtain ⟨a,am⟩ := Disc.inhabited C.circuit.connected
  apply propagate (P := fun v => v ∈ L ∨ C.idx.height v = 1 ∨ C.idx.height v = -1)
    C.conn (C.inside am) (.inl am) _ m
  intro u _ v _ e p
  by_cases h : v ∈ L
  · exact .inl h
  right
  rw [C.idx.contact e h]
  by_cases g : u ∈ L
  · exact C.idx.regular C.circuit g e (fun b => h b.right)
  rw [C.idx.away g]
  exact p.resolve_left g

lemma regular (m : x ∈ S) (e : G.Adj x y) (f : ¬Depth.Border L x y) :
    C.idx.color x y = 1 ∨ C.idx.color x y = -1 := by
  by_cases t : x ∈ L
  · exact C.idx.regular C.circuit t e f
  rw [C.idx.away t]
  exact (C.level m).resolve_left t

lemma interior (s : x ∈ S) (e : C.graph.Adj x y) : x ∈ C.face := by
  refine ⟨s,?_⟩
  by_cases g : x ∈ L
  · exact .inl g
  exact .inr ((C.idx.away g y).symm.trans (e.2.resolve_left (fun b => g b.left)))

lemma off_edge (s : x ∈ C.face) (off : x ∉ L) (e : G.Adj x y) :
    C.graph.Adj x y := ⟨e,.inr ((C.idx.away off y).trans (s.2.resolve_left off))⟩

omit [Fintype V] in
lemma not_border (h : ¬ Depth.Border L x y) : loop L x y = 0 := by
  simp [loop,show ¬Next L x y from fun m => h (.inl m),
    show ¬Next L y x from fun m => h (.inr m)]

lemma dichotomy (m : x ∈ S) (e : G.Adj x y) : C.count x y = 0 ∨ C.count x y = 2 := by
  by_cases f : Depth.Border L x y
  · exact f.elim (fun u => .inr (C.forward u)) (fun v => .inl (C.backward v))
  unfold count
  rw [not_border f]
  rcases C.regular m e f with r|r <;> rcases C.unit with q|q <;> simp [r,q]

lemma both (h : C.graph.Adj x y) (f : ¬Depth.Border L x y) : C.count x y = 2 := by
  unfold count
  rw [not_border f,h.2.resolve_left f]
  rcases C.unit with q|q <;> simp [q]

lemma of_count (m : x ∈ S) (e : G.Adj x y) (eq : C.count x y = 2) :
    C.graph.Adj x y := by
  refine ⟨e,?_⟩
  by_cases f : Depth.Border L x y
  · exact .inl f
  right
  unfold count at eq
  rw [not_border f] at eq
  rcases C.regular m e f with r|r <;> rcases C.unit with q|q <;> simp_all

/-- Directed incidence determines precisely which polygonal
arrows a patch on this side must contain. -/
theorem arrow_iff : Arrow C.graph C.face L x y ↔
    G.Adj x y ∧ x ∈ S ∧ y ∈ S ∧ C.count x y = 2 := by
  constructor
  · rintro ⟨s,t,h,f⟩
    have e : C.graph.Adj x y := h.elim id (fun j => C.boundary (.inl j))
    refine ⟨e.1,s.1,t.1,?_⟩
    by_cases r : Depth.Border L x y
    · exact C.forward (r.resolve_right f)
    exact C.both e r
  rintro ⟨e,s,t,h⟩
  have g := C.of_count s e h
  exact ⟨C.interior s g,C.interior t g.symm,.inl g,
    fun j => by have := C.backward j; omega⟩

#print axioms face
#print axioms graph
#print axioms count
#print axioms rim
#print axioms boundary
#print axioms forward
#print axioms backward
#print axioms level
#print axioms regular
#print axioms interior
#print axioms off_edge
#print axioms not_border
#print axioms dichotomy
#print axioms both
#print axioms of_count
#print axioms arrow_iff

end Sheet
end GNRS.Round
