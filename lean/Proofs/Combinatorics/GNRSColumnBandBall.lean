import Proofs.Combinatorics.GNRSColumnGeometryPortal
import Proofs.Combinatorics.GNRSColumnGeometryLevel

/-!
# Which high components a short band path can visit

In the common-formula argument of the pinned `interpolation.tex`, a
path into a new high component must cross an entrance near its endpoint.
Read its column word backwards until the first exit. The corresponding
visit supplies an actual path from the entrance, even if there are many
other crossings or zero-length switches. No minimizing path is required.

The radial comparison uses the definition of the capped distance. Each
genuine source path can be extended by the given path and two vertical
segments of length at most a/2. The cap is itself a separate competitor.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Band
open SimpleGraph Problem Links

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V} {R : Root G l o}
  {D : R.Contour} {I : Set ℝ} {u i j : R.Index} {m a B s t r : ℝ}

/-- Radial midpoint values can differ by at most the length of the
path plus one band width. The result includes disconnected source
components, for which the cap may be the only available competitor. -/
lemma spread (F : D.Band I u m m a B) (p : D.links.Travel I i s j t r) :
    D.radial I u m m B j ≤ D.radial I u m m B i + r + a := by
  unfold radial
  rw [← sub_le_iff_le_add, ← sub_le_iff_le_add]
  refine le_capped ?_ ?_
  · have nonneg := (abs_nonneg _).trans p.height
    linarith only [D.links.capped_le I u m B j m, F.pos, nonneg]
  · intro c q
    have bound := (((q.vertical p.back.finish).join p).vertical F.mid).bounds B
    have start := F.width s p.back.finish
    rw [abs_sub_comm] at start
    linarith only [bound, start, F.width t p.finish]

/-- A band path starting outside a high component and ending inside
it visits an entrance with at most r still to travel. Its starting
column is allowed to be below the threshold. -/
lemma entry (p : D.links.Travel I i s j t r) {d : ℝ}
    (hj : d ≤ D.radial I u m m B j)
    (outside : i ∉ high (D.bandGraph I) (D.radial I u m m B) d j) :
    ∃ k ∈ D.entrances I u m m B d (high (D.bandGraph I) (D.radial I u m m B) d j),
      ∃ h ∈ I, ∃ w ≤ r, D.links.Travel I k h j t w := by
  let C := high (D.bandGraph I) (D.radial I u m m B) d j
  obtain ⟨k,v,visit,_,edge,hk,hv⟩ :=
    (visits p.back).exit (· ∈ C) (high.self hj) outside
  have low : D.radial I u m m B v < d :=
    lt_of_not_ge fun above => hv (high.closed hk edge above)
  obtain ⟨h,w,z,hh,pre,post,eq⟩ := visit
  refine ⟨k,⟨hk,v,edge,low⟩,h,hh,w,?_,pre.back⟩
  linarith only [eq, (abs_nonneg _).trans post.height]

/-- If the two high endpoints are in distinct components, both are
within the length of the original path of an entrance of their own
component. No smallness assumption on the threshold is needed. -/
theorem common (_F : D.Band I u m m a B) (p : D.links.Travel I i s j t r)
    {d : ℝ} (hi : d ≤ D.radial I u m m B i) (hj : d ≤ D.radial I u m m B j) :
    j ∈ high (D.bandGraph I) (D.radial I u m m B) d i ∨
    (∃ k ∈ D.entrances I u m m B d (high (D.bandGraph I) (D.radial I u m m B) d j),
      ∃ h ∈ I, ∃ w ≤ r, D.links.Travel I k h j t w) ∧
    (∃ k ∈ D.entrances I u m m B d (high (D.bandGraph I) (D.radial I u m m B) d i),
      ∃ h ∈ I, ∃ w ≤ r, D.links.Travel I k h i s w) := by
  by_cases together : j ∈ high (D.bandGraph I) (D.radial I u m m B) d i
  · exact .inl together
  have apart : i ∉ high (D.bandGraph I) (D.radial I u m m B) d j := by
    intro h
    exact together ((high.eq h) ▸ high.self hj)
  exact .inr ⟨entry p hj apart,entry p.back hi together⟩

/-- Compose the final entrance path with a fixed two-portal cover.
In particular the portal pair may be chosen for the component before
the path and threshold witnesses are exposed. Apply to the reverse path
as well when both components have such covers. -/
theorem portal_entry (p : D.links.Travel I i s j t r) {d : ℝ}
    (hj : d ≤ D.radial I u m m B j)
    (outside : i ∉ high (D.bandGraph I) (D.radial I u m m B) d j)
    {x y : R.Index}
    (portals : ∀ k ∈ D.entrances I u m m B d
      (high (D.bandGraph I) (D.radial I u m m B) d j),
      D.Covers I m a x k ∨ D.Covers I m a y k) :
    (∃ w ≤ r + 200*a, D.links.Travel I x m j t w) ∨
    (∃ w ≤ r + 200*a, D.links.Travel I y m j t w) := by
  obtain ⟨k,hk,h,hh,w,hw,path⟩ := entry p hj outside
  have go (z : R.Index) (cover : D.Covers I m a z k) :
      ∃ c ≤ r + 200*a, D.links.Travel I z m j t c := by
    obtain ⟨c,q,bound⟩ := cover h hh
    exact ⟨c+w,by linarith only [bound,hw],q.join path⟩
  exact (portals k hk).imp (go x) (go y)

#print axioms spread
#print axioms entry
#print axioms common
#print axioms portal_entry

end GNRS.Column.Root.Contour.Band
