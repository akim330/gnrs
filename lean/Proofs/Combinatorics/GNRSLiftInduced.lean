import Proofs.Combinatorics.GNRSLiftModel
import Proofs.Combinatorics.GNRSRealSuppression

/-!
# Applying the lifting theorem in the GNRS minor convention

Translate between ambient branch sets and subtypes, including
isolated vertices of the target. The lifting result has no minimum
degree requirement and applies on any finite vertex set.
-/

noncomputable section
open scoped Classical
namespace GNRS.Lift
open SimpleGraph Disc Set

variable {I V : Type*} {F : SimpleGraph I} {G H : SimpleGraph V}
  {D K C L S : Set V} {B : I → Set V} {i j k l : I} {x y z : V}

open Problem

lemma Model.induced (w : Model F H K B) : Minor F (H.induce K) := by
  let f (i) (x : B i) : K := ⟨x,w.inside i x.property⟩
  refine minor_of_images B w.conn w.edge f ?_ (fun _ _ _ _ e _ => e)
  intro i j ne x y eq
  exact w.different ne x.property y.property (congrArg (fun u : K => u.val) eq)

lemma model_of_induced (h : Minor F (H.induce K)) : ∃ B, Model F H K B := by
  obtain ⟨A,c,d,e⟩ := h
  let f (i) (x : A i) : V := x.val.val
  refine ⟨fun i => Set.range (f i),?_,?_,?_,?_⟩
  · rintro i _ ⟨x,rfl⟩
    exact x.val.property
  · exact fun i => connected_range (c i) (f i) (fun _ _ e _ => e)
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
    have z : y.val = x.val := Subtype.ext eq
    exact Set.disjoint_left.mp (d i j ne) x.property (z ▸ y.property)
  intro i j t
  obtain ⟨x,hx,y,hy,r⟩ := e i j t
  exact ⟨_,⟨⟨x,hx⟩,rfl⟩,_,⟨⟨y,hy⟩,rfl⟩,r⟩

/-- Every triangle-free target lifts without changing its size. -/
theorem lift_minor [Finite V] (small : Small G D K) (sub : K ⊆ D)
    (free : ∀ i j k, F.Adj i j → F.Adj j k → ¬ F.Adj k i)
    (h : Minor F ((torso G (D \ K)).induce K)) : Minor F (G.induce D) := by
  obtain ⟨_,m⟩ := model_of_induced h
  exact (m.lift small free sub).induced

/-- No loss for complete bipartite targets, so one can iterate
disk compression without repeatedly increasing a clique parameter. -/
theorem lift_biclique [Finite V] {J : Type*} (small : Small G D K) (sub : K ⊆ D)
    (h : Minor (completeBipartiteGraph I J) ((torso G (D \ K)).induce K)) :
    Minor (completeBipartiteGraph I J) (G.induce D) := by
  refine lift_minor small sub ?_ h
  rintro (_|_) (_|_) (_|_) <;> simp [completeBipartiteGraph]


#print axioms Model.induced
#print axioms model_of_induced
#print axioms lift_minor
#print axioms lift_biclique

end GNRS.Lift
