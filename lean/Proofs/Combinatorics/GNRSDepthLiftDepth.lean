import Proofs.Combinatorics.GNRSDepthCapping

/-!
# Injective relabeling preserves bounded transactions

The ambient graph may acquire extra isolated labels. Every vertex
of a path starting at a labeled endpoint is itself labeled. This
permits projection, even for length-zero paths. Erasing any loops
of the projected walks only shrinks the supports.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure
variable {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {η : V ↪ W}
  {S T C : Set V} {B D : Set W} {a g p k n : ℕ}

namespace Transport

theorem support {x y z : W} (w : (G.map η).Walk x y) (start : x ∈ Set.range η)
    (m : z ∈ w.support) : z ∈ Set.range η := by
  induction w with
  | nil =>
    simpa using (show z = _ from List.mem_singleton.mp m) ▸ start
  | @cons x y v e w ih =>
    rw [Walk.support_cons,List.mem_cons] at m
    rcases m with rfl|h
    · exact start
    obtain ⟨u,r,_,_,f⟩ := (map_adj η G x y).mp e
    exact ih ⟨r,f⟩ h

theorem linkage [Nonempty V] (h : Grid.Linkage (G.map η) (η '' S) (η '' T) k) :
    Grid.Linkage G S T k := by
  have inv := Function.leftInverse_invFun η.injective
  let f : G.map η →g G := ⟨Function.invFun η,by
    intro x y e
    obtain ⟨u,v,m,rfl,rfl⟩ := (map_adj η G x y).mp e
    simpa only [inv _] using m⟩
  have left (v : V) : f (η v) = v := inv v
  obtain ⟨a,b,w,good,sep⟩ := h
  have proj (i : Fin k) (v : V) (m : v ∈ ((w i).map f).bypass.support) :
      η v ∈ (w i).support := by
    have r := ((w i).map f).support_bypass_subset_support m
    rw [Walk.support_map] at r
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp r
    obtain ⟨x,_,hx⟩ := (good i).1
    obtain ⟨u,rfl⟩ := support (w i) ⟨x,hx⟩ hz
    rwa [left]
  refine ⟨fun i => f (a i),fun i => f (b i),fun i => ((w i).map f).bypass,?_,
    fun i j ne z hi hj => sep i j ne _ (proj i z hi) (proj j z hj)⟩
  intro i
  obtain ⟨⟨x,m,u⟩,⟨y,l,v⟩,_⟩ := good i
  refine ⟨?_,?_,Walk.bypass_isPath _⟩
  · change f (a i) ∈ S
    rwa [← u,left]
  change f (b i) ∈ T
  rwa [← v,left]

end Transport

theorem Bounded.map {r : Fin n → V} (h : Bounded G r k) (i : V ↪ W) :
    Bounded (G.map i) (fun j => i (r j)) k := by
  intro t pos low links
  let _ : Nonempty V := ⟨r ⟨t,low⟩⟩
  apply h t pos low
  apply Transport.linkage (η := i)
  simpa only [Set.image_image] using links

#print axioms Transport.support
#print axioms Transport.linkage
#print axioms Bounded.map

end GNRS.Depth
