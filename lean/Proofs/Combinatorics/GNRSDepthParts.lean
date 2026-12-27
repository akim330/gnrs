import Proofs.Combinatorics.GNRSDepthReach

/-!
# Incidence conditions for the retained host

A vertex in a cell has a unique home. Every perimeter vertex is
accounted for by the supplied site list of its pole. When there is
at least one pole, a total home map is obtained by assigning the
remaining ordinary vertices any pole.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {G : SimpleGraph V} {a g p k : ℕ}


namespace Patch
variable {P : Patch G a g p k} {i j : Fin P.q} {x y : V}


namespace Trim
variable (U : Trim P)


/-- A default index is used only outside all cells. -/
def home (hq : 0 < P.q) (x : U.main) : Fin P.q :=
  if h : ∃ i, x.val ∈ P.cell i then Classical.choose h else ⟨0,hq⟩

theorem home_eq (hq : 0 < P.q) {x : U.main} (hx : x.val ∈ P.cell i) :
    U.home hq x = i := by
  have h : ∃ j, x.val ∈ P.cell j := ⟨i,hx⟩
  rw [home,dite_eq_left h]
  exact unique (Classical.choose_spec h) hx

theorem assigned (hq : 0 < P.q) (t : U.portSet) :
    U.home hq t.val = U.owner t := by
  obtain ⟨b,hb,_⟩ := P.exactSite (U.port.symm t)
  have m := P.ports _ b
  rw [hb] at m
  exact U.home_eq hq m

theorem used : Function.Surjective U.owner :=
  fun i => ⟨U.port (P.site i ⟨0,P.positive i⟩),P.owner i _⟩

theorem parts_edge (hq : 0 < P.q) (x y : U.main) (e : U.host.Adj x y) :
    (x ∈ U.ordinarySet ∧ y ∈ U.ordinarySet ∧ U.ground.Adj x y) ∨
      (U.home hq x = U.home hq y ∧ (x ∈ U.ordinarySet → x ∈ U.portSet) ∧
        (y ∈ U.ordinarySet → y ∈ U.portSet)) := by
  rcases e.2 with base | ⟨i,b,xm,ym⟩
  · exact .inl ⟨base.2.1,base.2.2,base⟩
  exact .inr ⟨(U.home_eq hq xm.1).trans (U.home_eq hq ym.1).symm,U.contact xm,U.contact ym⟩

/-- Incidence and edge coverage, including all the panel edges
added by the completion. -/
def parts (hq : 0 < P.q) : Parts U.host U.ground U.ordinarySet U.portSet U.owner where
  sub := fun _ _ h => U.base h
  inside := U.inside
  used := U.used
  home := U.home hq
  agrees := U.assigned hq
  edge := U.parts_edge hq

/-- Perimeter lists are injective by the unique site property. -/
theorem site_injective (i : Fin P.q) : Function.Injective (P.site i) := by
  intro b c eq
  have h := P.exactSite (P.site i c)
  rw [P.owner] at h
  exact h.unique eq rfl

#print axioms home
#print axioms home_eq
#print axioms assigned
#print axioms used
#print axioms parts_edge
#print axioms parts
#print axioms site_injective

end Trim
end Patch
end GNRS.Depth
