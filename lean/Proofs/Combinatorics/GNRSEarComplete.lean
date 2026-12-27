import Proofs.Combinatorics.GNRSEarOpposed

/-!
# Cylindrical rendition when large crooked transactions are absent

At each step use a ladder with 3k+6 paths at each end and k middle
paths. One end has no cross. Its guarded disk gives a safe peel, so
induction yields a final society of depth less than 8k+10. All faces
removed along the way are recorded explicitly by the rendition.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V}
    {L A B : List V} {k : ℕ}

theorem planar_step [Finite V] (nd : L.Nodup) (rim : nodes L ⊆ S)
    (robust : Robust G S (nodes L)) (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k)
    (eq : L = A ++ B) (s : Ladder G S (nodes L) A B (width k + (k + width k))) :
    Step G S L k := by
  have n : (A ++ B).Nodup := eq ▸ nd
  obtain ⟨na,nb,_⟩ := List.nodup_append'.mp n
  obtain ⟨A₁,C,D,B₁,ae,be,p,t,_,_,sep⟩ := s.cut na nb (by omega)
  have nc := (List.nodup_append'.mp (show (A₁ ++ C).Nodup from ae ▸ na)).2.1
  have nd' := (List.nodup_append'.mp (show (D ++ B₁).Nodup from be ▸ nb)).1
  obtain ⟨A₂,A₃,B₃,B₂,ce,de,m,q,inside,_,off⟩ :=
    t.cut nc nd' (by unfold width; omega)
  have rot : L ~r ((B₁ ++ A₁) ++ (A₂ ++ (A₃ ++ B₃) ++ B₂)) := by
    simpa only [eq,ae,be,ce,de,List.append_assoc] using
      (List.isRotated_append (l := A₁ ++ A₂ ++ A₃ ++ B₃ ++ B₂) (l' := B₁))
  obtain ⟨U,left,u⟩ := district nd rim robust p m (sep.mono_right inside) rot
  have away : Disjoint q.mirror.tracks m.mirror.tracks := by
    rw [q.mirror_tracks,m.mirror_tracks]
    exact off.symm
  obtain ⟨W,right,w⟩ := district nd rim robust q.mirror m.mirror away (opposite rot)
  rw [m.mirror_tracks] at right
  rcases one_clear left right hk absent with a|b
  · exact (left.sector a).step p u hk absent
  exact (right.sector b).step q.mirror w hk absent

/-- The robust case gives actual disk patches on the original graph. -/
theorem robust_rendition [Finite V] (nd : L.Nodup) (long : 3 ≤ L.length)
    (inside : nodes L ⊆ S) (robust : Robust G S (nodes L)) (hk : 4 ≤ k)
    (absent : ¬ Crooked G S L.get k) : Rendition G (8*k+10) S L := by
  apply by_steps _ nd long inside robust absent
  intro D _ R r _ sub strong no bad
  obtain ⟨A,B,e,⟨s⟩⟩ := ladder (m := width k + (k + width k)) r sub hk
    (by unfold width; omega) (by unfold width; omega) no bad
  exact planar_step r sub strong hk no e s

/-- In general first compress components having at most three
attachments, retaining all boundary vertices and their order. -/
theorem rendition [Finite V] (nd : L.Nodup) (long : 3 ≤ L.length)
    (inside : nodes L ⊆ S) (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k) :
    ∃ K, nodes L ⊆ K ∧ K ⊆ S ∧ Small G S K ∧
      Rendition (torso G (S \ K)) (8*k+10) K L := by
  obtain ⟨K,keep,sub,small,robust⟩ := Disc.compress G inside
  exact ⟨K,keep,sub,small,robust_rendition nd long keep robust hk
    (fun h => absent (h.lift sub (fun i => keep (L.get_mem i)) small))⟩

/-- The same theorem with an injective finite port enumeration. -/
theorem on_ports [Finite V] {n : ℕ} {f : Fin n → V}
    (inj : Function.Injective f) (long : 3 ≤ n) (inside : Set.range f ⊆ S)
    (hk : 4 ≤ k) (absent : ¬ Crooked G S f k) :
    ∃ K, Set.range f ⊆ K ∧ K ⊆ S ∧ Small G S K ∧
      Rendition (torso G (S \ K)) (8*k+10) K (List.ofFn f) := by
  generalize eq : List.ofFn f = L
  have len : n = L.length := by rw [← eq,List.length_ofFn]
  subst n
  have e : f = L.get := by
    apply List.ofFn_injective
    rwa [List.ofFn_get]
  subst f
  rw [← nodes_range] at inside ⊢
  exact rendition inj.nodup long inside hk absent

#print axioms planar_step
#print axioms robust_rendition
#print axioms rendition
#print axioms on_ports
end GNRS.Ear
