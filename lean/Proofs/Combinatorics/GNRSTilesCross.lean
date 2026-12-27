import Proofs.Combinatorics.GNRSTilesArcs
import Proofs.Combinatorics.GNRSFlatTarget

/-!
# No crossing after deleting a pole

A crossing on a listed boundary would supply a K₅ minor together
with its pole. The other poles and all their spokes may remain.
Separate corollaries give the same conclusion on the original
vertex type.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}
variable {A B C D E P Q R : Set V}

variable {q : ℕ} {r : Fin q → List V}

/-- A universal neighbor of a circuit rules out a crossing in
every set avoiding that one neighbor. -/
theorem clear (C : Round.Circuit G L) (excluded : Trace.TwoExcluded G)
    (spoke : ∀ x ∈ nodes L, G.Adj e x) (off : e ∉ S) : Disc.Clear G S L := by
  intro a b c d order w
  obtain ⟨x,y,z,t,A,B,ord,cross⟩ := w.trim order C.nd
  obtain ⟨U,W,O,N,h⟩ := four_arcs ord
  exact alternating C h excluded spoke off cross

theorem indexed (nd : L.Nodup) (h : Disc.Clear G S L) :
    Flat.NoCross G S L.get := by
  intro i j k l ij jk kl A B sa sb ca cb d ai ak bj bl
  exact h ((Ear.four_indices nd).mpr ⟨ij,jk,kl⟩) ⟨A,B,sa,sb,ca,cb,d,ai,ak,bj,bl⟩

/-- Crossings in the old graph lift to crossings disjoint from
any designated new pole. -/
theorem mapped (C : (G.induce A).Connected) (r : Fin q → List V) :
    ((capped G r).induce (Sum.inl '' A)).Connected := by
  have eq : Sum.inl '' A = Set.range (fun x : A => (Sum.inl x.val : V ⊕ Fin q)) := by
    ext x
    exact ⟨by rintro ⟨y,h,rfl⟩; exact ⟨⟨y,h⟩,rfl⟩,
      by rintro ⟨⟨y,h⟩,rfl⟩; exact ⟨y,h,rfl⟩⟩
  rw [eq]
  exact Problem.connected_range C _ (fun _ _ e _ => e)

theorem clear_capped (ex : Trace.TwoExcluded (capped G r)) (i : Fin q)
    (C : Round.Circuit G (r i)) :
    Disc.Clear (capped G r) {Sum.inr i}ᶜ ((r i).map Sum.inl) := by
  apply clear (on_cap C r) ex (e := .inr i) _ (by simp)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (mem_nodes.mp hx)
  exact hy

/-- The order of positions is that of the actual circuit. -/
theorem on_original (ex : Trace.TwoExcluded (capped G r)) (i : Fin q)
    (C : Round.Circuit G (r i)) (S : Set V) : Flat.NoCross G S (r i).get := by
  apply indexed C.nd
  intro a b c d order p
  obtain ⟨A,B,_,_,ca,cb,dis,ha,hc,hb,hd⟩ := p
  apply clear_capped ex i C (order.map Sum.inl)
  refine ⟨_,_,?_,?_,mapped ca r,mapped cb r,?_,⟨_,ha,rfl⟩,⟨_,hc,rfl⟩,⟨_,hb,rfl⟩,⟨_,hd,rfl⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    simp
  · rintro _ ⟨x,_,rfl⟩
    simp
  exact Set.disjoint_image_of_injective Sum.inl_injective dis

theorem Disk.no_cross (D : Disk G S L) (T : Set V) :
    Flat.NoCross G T L.get :=
  on_original D.planar 0 D.circuit T

theorem Ring.no_cross (D : Ring G S L M) (T : Set V) :
    Flat.NoCross G T L.get :=
  on_original D.planar 0 D.circuit T

/-- The lower pole is removed and the upper one retained. -/
theorem Ring.lower (D : Ring G S L M) :
    Flat.NoCross (capped G (rims L M)) {Sum.inr 0}ᶜ
      (L.map (Sum.inl : V → V ⊕ Fin 2)).get :=
  indexed D.capped_circuits.1.nd (clear_capped D.planar 0 D.circuit)

/-- The upper pole is removed and the lower one retained. -/
theorem Ring.upper (D : Ring G S L M) :
    Flat.NoCross (capped G (rims L M)) {Sum.inr 1}ᶜ
      (M.map (Sum.inl : V → V ⊕ Fin 2)).get :=
  indexed D.capped_circuits.2.nd (clear_capped D.planar 1 D.swap.circuit)

#print axioms clear
#print axioms indexed
#print axioms mapped
#print axioms clear_capped
#print axioms on_original
#print axioms Disk.no_cross
#print axioms Ring.no_cross
#print axioms Ring.lower
#print axioms Ring.upper

end GNRS.Tiles
