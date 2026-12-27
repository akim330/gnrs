import Proofs.Combinatorics.GNRSEarOrder
import Proofs.Combinatorics.GNRSBendMove

/-!
# Carrying a transaction from one rim to another

The same private reserves realize a crooked transaction when the two
rims have identical intersections with those reserves, and the cyclic
orders agree there. In particular the unused part of either rim can
be replaced without changing the transaction.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S D : Set V} {n m k : ℕ} {f : Fin n → V}
  {M : Bend.Family n} {U : Bend.Chord n → Set V} {L R : List V}

lemma Routes.mark (r : Routes G S f M U) {i : Fin n} :
    Bend.Marked M i ↔ f i ∈ used M U := by
  exact ⟨fun ⟨p,hp,h⟩ => ⟨p,hp,((r.route _ hp).ends i).mpr h⟩,
    fun ⟨p,hp,h⟩ => ⟨p,hp,((r.route _ hp).ends i).mp h⟩⟩

lemma Routes.reindex (r : Routes G S f M U) (sub : S ⊆ D)
    (g : Fin m → V) (inj : Function.Injective g) (φ : Fin n → Fin m)
    (eq : ∀ i, Bend.Marked M i → g (φ i) = f i)
    (back : ∀ j, g j ∈ used M U → g j ∈ Set.range f) :
    ∃ W, Routes G D g (M.image fun p => p.image φ) W := by
  have old (q) (hq : q ∈ M.image fun p => p.image φ) :
      ∃ p ∈ M, p.image φ = q := Finset.mem_image.mp hq
  choose! inv mem image using old
  refine ⟨fun q => U (inv q),?_,?_⟩
  · intro q hq
    have hp := mem q hq
    have path := r.route _ hp
    refine ⟨path.sub.trans sub,path.conn,?_⟩
    intro j
    conv => rhs; rw [← image q hq,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨i,e⟩ := back j ⟨_,hp,h⟩
      have hi := (path.ends i).mp (e.symm ▸ h)
      exact ⟨i,hi,inj ((eq i ⟨_,hp,hi⟩).trans e)⟩
    rintro ⟨i,hi,rfl⟩
    rw [eq i ⟨_,hp,hi⟩]
    exact (path.ends i).mpr hi
  intro p hp q hq ne
  exact r.disjoint _ (mem _ hp) _ (mem _ hq) fun e =>
    ne ((image _ hp).symm.trans ((congrArg (fun t => Finset.image φ t) e).trans (image _ hq)))

lemma Routes.transfer {M : Bend.Family L.length} {U : Bend.Chord L.length → Set V}
    (r : Routes G S L.get M U) (h : Bend.Crooked M) (card : M.card = k)
    (pos : 0 < k) (nd : L.Nodup) (nd' : R.Nodup) (sub : S ⊆ D)
    (same : ∀ x ∈ used M U, x ∈ L ↔ x ∈ R)
    (ord : ∀ x ∈ used M U, ∀ y ∈ used M U, ∀ z ∈ used M U,
      Subcycle [x,y,z] L → Subcycle [x,y,z] R) :
    Crooked G D R.get k := by
  classical
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (pos.trans_eq card.symm)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < p.card by rw [h.two p hp]; decide)
  have ma : Bend.Marked M a := ⟨p,hp,ha⟩
  have pt (i) (hi : Bend.Marked M i) : ∃ j, R.get j = L.get i :=
    List.mem_iff_get.mp ((same _ (r.mark.mp hi)).mp (L.get_mem _))
  have : Nonempty (Fin R.length) := ⟨(pt a ma).choose⟩
  choose! φ eq using pt
  have inj (i j) (hi : Bend.Marked M i) (hj : Bend.Marked M j) (e : φ i = φ j) :
      i = j := nd.injective_get (by rw [← eq i hi,← eq j hj,e])
  have o (i j t) (hi : Bend.Marked M i) (hj : Bend.Marked M j) (ht : Bend.Marked M t)
      (c : Bend.Between i j t) : Bend.Between (φ i) (φ j) (φ t) := by
    rw [← subcycle_indices nd',eq i hi,eq j hj,eq t ht]
    exact ord _ (r.mark.mp hi) _ (r.mark.mp hj) _ (r.mark.mp ht) ((subcycle_indices nd).mpr c)
  obtain ⟨crook,size⟩ := h.reindex ⟨a,ma⟩ inj o
  obtain ⟨W,u⟩ := r.reindex sub R.get nd'.injective_get φ eq (fun j hj =>
    List.mem_iff_get.mp ((same _ hj).mpr (R.get_mem j)))
  exact ⟨_,W,crook,size.trans card,u⟩

lemma Crooked.rotate (h : Crooked G S L.get k) (pos : 0 < k) (nd : L.Nodup)
    (rot : L ~r R) : Crooked G S R.get k := by
  obtain ⟨M,U,c,sz,r⟩ := h
  exact r.transfer c sz pos nd (rot.nodup_iff.mp nd) Subset.rfl
    (fun _ _ => rot.mem_iff) (fun _ _ _ _ _ _ sub => sub.rotated rot)

#print axioms Routes.mark
#print axioms Routes.reindex
#print axioms Routes.transfer
#print axioms Crooked.rotate
end GNRS.Ear
