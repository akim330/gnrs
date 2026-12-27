import Proofs.Combinatorics.GNRSDepthLink

/-!
# Turning one vertex into a pole

Keep the host unchanged. Remove o from the ordinary base and use
one site at each former neighbor. The capped graph is isomorphic
to the original graph, so no new cellular embedding is needed.
Every bag has just the pole and the current neighbor.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

namespace Plain
variable {G : SimpleGraph V} {r g p w m : ℕ}


def rest (o : V) := {x | x ≠ o}

def index (_ : G.neighborSet o) : Fin 1 := 0

theorem inside (G : SimpleGraph V) (o : V) : G.neighborSet o ⊆ rest o :=
  fun _ h => (show G.Adj _ _ from h).ne.symm

/-- The formal pole is just another name for the removed vertex. -/
def forget (G : SimpleGraph V) (o : V) :
    auxiliary G (rest o) (G.neighborSet o) index ≃g G where
  toFun
    | .inl x => x.val
    | .inr _ => o
  invFun x := if h : x ≠ o then .inl ⟨x,h⟩ else .inr 0
  left_inv := by
    rintro (x | i)
    · exact dite_eq_left x.property
    · have e : i = 0 := Subsingleton.elim _ _
      subst i
      exact dite_eq_right (not_not.mpr rfl)
  right_inv x := by
    dsimp only
    by_cases h : x ≠ o
    · rw [dite_eq_left h]
    rw [dite_eq_right h]
    exact (not_not.mp h).symm
  map_rel_iff' := by
    rintro (x | i) (y | j)
    · rfl
    · exact ⟨fun e => ⟨Adj.symm e,Subsingleton.elim _ _⟩,fun ⟨h,_⟩ => Adj.symm h⟩
    · exact ⟨fun e => ⟨e,Subsingleton.elim _ _⟩,fun ⟨h,_⟩ => h⟩
    exact ⟨fun h => (show G.Adj o o from h).ne rfl,False.elim⟩

def parts (G : SimpleGraph V) (o : V) (h : (G.neighborSet o).Nonempty) :
    Parts G G (rest o) (G.neighborSet o) index where
  sub := le_rfl
  inside := inside G o
  used i := ⟨⟨_,h.choose_spec⟩,Subsingleton.elim _ _⟩
  home _ := 0
  agrees _ := rfl
  edge x y e := by
    by_cases hx : x = o
    · subst x
      exact .inr ⟨rfl,fun h => (h rfl).elim,fun _ => e⟩
    by_cases hy : y = o
    · subst y
      exact .inr ⟨rfl,fun _ => e.symm,fun h => (h rfl).elim⟩
    exact .inl ⟨hx,hy,e⟩

variable {o : V}

/-- Each incident edge supplies a two-element bag. -/
def bag (t : G.neighborSet o) : Set V := {o,t.val}

theorem small (t : G.neighborSet o) : (bag t).ncard ≤ 2 := by
  exact (Set.ncard_insert_le o {t.val}).trans (by simp)

theorem site (t : G.neighborSet o) : t.val ∈ bag t := .inr rfl

theorem extra (x y : V) (e : G.Adj x y) (off : ¬ (Steiner.internal G (rest o)).Adj x y) :
    ∃ t : G.neighborSet o, x ∈ bag t ∧ y ∈ bag t := by
  by_cases hx : x = o
  · subst x
    exact ⟨⟨y,e⟩,.inl rfl,.inr rfl⟩
  by_cases hy : y = o
  · subst y
    exact ⟨⟨x,e.symm⟩,.inr rfl,.inl rfl⟩
  exact (off ⟨e,hx,hy⟩).elim

theorem occurs (L : SimpleGraph (G.neighborSet o)) (conn : L.Connected)
    (x : V) (which : x ∉ rest o ∨ x ∈ G.neighborSet o) :
    (L.induce {t | x ∈ bag t}).Connected := by
  by_cases hx : x = o
  · subst x
    have eq : {t : G.neighborSet o | o ∈ bag t} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => .inl rfl)
    rw [eq]
    exact (induceUnivIso L).connected_iff.mpr conn
  have h := which.resolve_left (not_not.mpr hx)
  let t : G.neighborSet o := ⟨x,h⟩
  have eq : {u : G.neighborSet o | x ∈ bag u} = {t} := by
    ext u
    refine ⟨fun hm => Subtype.ext ?_,?_⟩
    · exact ((show x = o ∨ x = u.val from hm).resolve_left hx).symm
    intro he
    have : u = t := he
    subst u
    exact site t
  rw [eq]
  exact ⟨Preconnected.of_subsingleton⟩

#print axioms rest
#print axioms index
#print axioms inside
#print axioms forget
#print axioms parts
#print axioms bag
#print axioms small
#print axioms site
#print axioms extra
#print axioms occurs

end Plain
end GNRS.Depth
