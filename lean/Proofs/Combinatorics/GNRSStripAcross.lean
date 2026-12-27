import Proofs.Combinatorics.GNRSStripDeparture

/-!
# Private reserves from a linkage of two sets of gates

The graph supporting the original linkage can be any common
restriction of the two cuts that keeps both collars. Extending
it needs only the first radial segments in the larger graph.
No disjointness of the original paths from earlier wheels is
assumed.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


lemma Nest.band_subset (u : Nest G Z K R D₀ U) (ha : 1 ≤ a) (ad : a+r ≤ d) :
    U.band a r ⊆ K := by
  rintro x (⟨t,l,h,m⟩|⟨t,l,h,j,m⟩)
  · exact (u.near t (by omega) (by omega) m).1
  exact (u.mid t (by omega) (by omega) j m).1

namespace Halo

lemma other (l : Halo G Z K R D₀ L) (dis : Disjoint J K) : J ⊆ l.society :=
  fun _ m => l.society_iff.mpr (.inl fun a => Set.disjoint_left.mp dis m a.1)

lemma joint (l : Halo G Z K R D₀ L) (j : Halo G Z J S D₁ L') (dis : Disjoint K J) :
    l.Local (l.rest ⊓ j.rest) ∧ j.Local (l.rest ⊓ j.rest) :=
  ⟨l.local_inf j dis,inf_comm j.rest l.rest ▸ j.local_inf l dis.symm⟩

#print axioms other
#print axioms joint
end Halo

namespace Oriented

variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  {j : Halo G Z J S D₁ (T.wheel a').rim}
  {f : Fin k → Fin n} {g : Fin k → Fin n'} {r' : ℕ} {F : SimpleGraph V}

/-- The upper and lower assignments keep their unpermuted gate
indices through two independently chosen index maps. -/
theorem from_linkage (u : Nest G Z K R D₀ U) (v : Oriented U a l)
    (s : Nest G Z J S D₁ T) (t : Oriented T a' j)
    (dis : Disjoint K J) (left : l.Local H) (right : j.Local H)
    (ha : 1 ≤ a) (ha' : 1 ≤ a') (ad : a+1+r ≤ d) (ad' : a'+1+r' ≤ d')
    (link : Grid.Linkage H (U.outgoing a f) (T.outgoing a' g) k)
    (le : H ≤ F) (sub : l.society ∩ j.society ⊆ X)
    (in₁ : U.band a 1 ⊆ X) (in₂ : T.band a' 1 ⊆ X)
    (lines : ∀ i, Line F (U.start a i) (U.stop a i)
      (Depth.segment (U.start a i) (U.mid a i) (U.stop a i)))
    (lines' : ∀ i, Line F (T.start a' i) (T.stop a' i)
      (Depth.segment (T.start a' i) (T.mid a' i) (T.stop a' i))) :
    ∃ α β : Fin k → Fin k, ∃ W,
      Channel.Across F X (U.band (a+1) r ∪ T.band (a'+1) r')
        (U.stop a ∘ (f ∘ α)) (T.stop a' ∘ (g ∘ β)) W := by
  have old : U.outgoing a f ⊆ l.society ∩ j.society := by
    intro x m
    have rim := U.outgoing_sub (by omega) f m
    exact ⟨l.in_society rim,j.other dis (l.rim rim).1⟩
  obtain ⟨α,β,W,paths⟩ := Channel.Across.from_link link old
    (fun _ _ e => ⟨l.before (left.sub e.symm),j.before (right.sub e.symm)⟩) le
  have fi : Function.Injective (f ∘ α) := fun _ _ eq =>
    paths.left_inj (congrArg (U.start a) eq)
  have gi : Function.Injective (g ∘ β) := fun _ _ eq =>
    paths.right_inj (congrArg (T.start a') eq)
  have p := u.band_subset ha (by omega : a+1 ≤ d)
  have q := s.band_subset ha' (by omega : a'+1 ≤ d')
  have p' := u.band_subset (by omega : 1 ≤ a+1) ad
  have q' := s.band_subset (by omega : 1 ≤ a'+1) ad'
  let E := U.band (a+1) r ∪ T.band (a'+1) r'
  have first : E ∩ U.band a 1 ⊆ U.band (a+1) r := fun _ e =>
    e.1.resolve_right fun y => Set.disjoint_left.mp dis (p e.2) (q' y)
  have second : E ∩ T.band a' 1 ⊆ T.band (a'+1) r' := fun _ e =>
    e.1.resolve_left fun y => Set.disjoint_left.mp dis (p' y) (q e.2)
  have up := v.launch u ha ad lines in₁ (Set.inter_subset_left (t := j.society)) first fi
  have down := t.launch s ha' ad' lines' in₂ (Set.inter_subset_right (s := l.society)) second gi
  refine ⟨α,β,_,up.add down paths sub (Set.disjoint_union_right.mpr
    ⟨(v.departs u ha ad).mono_left inter_subset_left,
      (t.departs s ha' ad').mono_left inter_subset_right⟩) ?_⟩
  exact fun _ _ => dis.mono ((U.departure_band (by omega) _).trans p)
    ((T.departure_band (by omega) _).trans q)

#print axioms from_linkage
end Oriented
#print axioms Nest.band_subset
end GNRS.Flat
