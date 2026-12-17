/-
DR-026: A Session Is Durable and Resumable, Stored as One File Per Session.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Outcome
import AutoSEModel.Session.Store
import AutoSEModel.Tier
import AutoSEModel.DR.DR026Py

namespace AutoSE.DR.DR_026

/-- "A session is written to disk after every turn, and can be picked up again." (DR-026.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.Store.every_turn_saved

/-- "One file per session rather than one index, so a corrupt or unreadable session costs that session and nothing else — the listing skips it and reports why, rather than failing wholesale." (DR-026.c2) -/
def c2 : Prop := type_of% @AutoSE.Outcome.corruption_costs_one

/-- "Writes go to a temporary file and are renamed into place, so an interrupted save leaves the previous version intact instead of a truncated one." (DR-026.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Store.interrupted_save_keeps_previous

/-- "Ids are `YYYYMMDD-HHMMSS-<random>`: time-ordered so a directory listing is chronological and "the latest session" needs no index" (DR-026.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.Store.utc_ids_chronological

/-- "An id is reduced to alphanumerics, `-` and `_` before it becomes a filename, so nothing derived from one can escape the sessions directory." (DR-026.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.Store.safe_id_cannot_escape

/-- "The directory gets a `.gitignore` containing `*` on first write." (DR-026.c6) -/
def c6 : Prop := type_of% @AutoSE.Session.Store.gitignore_on_first_write

/-- "A record naming a version this build does not understand is **refused with an explanation** rather than parsed optimistically" (DR-026.c7) -/
def c7 : Prop := type_of% @AutoSE.Session.Store.only_format_one_parsed

/-- "Never a raw tool transcript, never an intermediate stage artifact." (DR-026.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.Store.no_transcript_or_artifact_stored

/-- "`Session.persist()` catches everything and emits `session_save_failed`." (DR-026.c9) -/
def c9 : Prop := type_of% @AutoSE.Session.Store.persist_catches_everything

/-- "`restore()` puts the stored tier through DR-003's ratchet rather than assigning it, so resuming a `forge` session cannot silently drop to `spark`, and a session already higher than the record is not pulled down." (DR-026.c10) -/
def c10 : Prop := type_of% @AutoSE.restored_never_lowers

/-- "256 KiB per file, 8 MiB per session. A change past a cap keeps its path and its place in the history and loses its content, marked unrestorable with the reason" (DR-026.c11) -/
def c11 : Prop := type_of% @AutoSE.Session.Store.stored_content_capped

/-- "The session budget is spent newest-turn-first, because the recent turns are the ones anyone would actually undo." (DR-026.c12) -/
def c12 : Prop := type_of% @AutoSE.Session.Store.newest_first

/-- "`autose --resume <id>` takes an id or an unambiguous prefix of one." (DR-026.c13) -/
def c13 : Prop := type_of% @AutoSE.Session.Store.resolve_id_or_prefix

/-- "Sessions are pruned to the most recent 50, so the directory does not grow without limit." (DR-026.c14) -/
def c14 : Prop := type_of% @AutoSE.Session.Store.sessions_pruned_most_recent

/-- "`restore()` re-bounds what it loads, so a record written under a larger cap cannot smuggle a longer history in." (DR-026.c15) -/
def c15 : Prop := type_of% @AutoSE.Session.Store.restore_rebounds

/-- "Changes an undo put back (a turn's `undone`) are held to the same two caps. They are charged after every turn's changes, newest turn first, so content kept only for the record never costs a change that can still be undone its content." (DR-026.c16) -/
def c16 : Prop := type_of% @AutoSE.Session.Store.undone_charged_last

/-- "A change past a cap keeps its path and its place in the history and loses its content, marked unrestorable with the reason — so a resumed session says "this file changed, and I can no longer put it back" rather than either lying about it" (DR-026.c17) -/
def c17 : Prop := type_of% @AutoSE.Session.Store.dropped_content_keeps_kind

/-- "Pruning counts only files named as an AutoSE session id is named (`YYYYMMDD-HHMMSS-` and six hex digits), and leaves every other file in the directory, such as a copy saved under another name, where it is." (DR-026.c18) -/
def c18 : Prop := type_of% @AutoSE.Session.Store.prune_counts_only_session_names

/-- DR-026 decides: a session is saved after every turn, one file per session written by rename
into a git-ignored directory, and a failed save never breaks the turn; ids are time-ordered and
filename-safe, and `--resume` takes an id or a unique prefix; a record holds no raw transcript or
stage artifact, refuses a version it does not know, and caps its stored content, spending the
budget on the newest turns first and undone changes last, with a dropped change still named;
resuming re-applies the tier ratchet and the caps; and only the 50 most recent session files are
kept, other files left alone. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c6 ∧ c9) ∧ (c4 ∧ c5 ∧ c13) ∧ (c7 ∧ c8 ∧ c11 ∧ c12 ∧ c16 ∧ c17) ∧ (c10 ∧ c15) ∧ (c14 ∧ c18)

/-- **DR-026**, the headline. -/
@[dr_claim "DR-026"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Session.Store.every_turn_saved, @AutoSE.Outcome.corruption_costs_one, @AutoSE.Session.Store.interrupted_save_keeps_previous, @AutoSE.Session.Store.gitignore_on_first_write, @AutoSE.Session.Store.persist_catches_everything⟩, ⟨@AutoSE.Session.Store.utc_ids_chronological, @AutoSE.Session.Store.safe_id_cannot_escape, @AutoSE.Session.Store.resolve_id_or_prefix⟩, ⟨@AutoSE.Session.Store.only_format_one_parsed, @AutoSE.Session.Store.no_transcript_or_artifact_stored, @AutoSE.Session.Store.stored_content_capped, @AutoSE.Session.Store.newest_first, @AutoSE.Session.Store.undone_charged_last, @AutoSE.Session.Store.dropped_content_keeps_kind⟩, ⟨@AutoSE.restored_never_lowers, @AutoSE.Session.Store.restore_rebounds⟩, ⟨@AutoSE.Session.Store.sessions_pruned_most_recent, @AutoSE.Session.Store.prune_counts_only_session_names⟩⟩

end AutoSE.DR.DR_026

