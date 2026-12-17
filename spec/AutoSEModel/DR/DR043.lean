/-
DR-043: The Dashboard Raises Desktop Notifications for What Waits on the Person.

Every rule of the decision as a named `Prop` (the statement of the theorem that proves it, over
`AutoSEModel.Dashboard.Notify`, the page scripts' logic checked in node), each quoting the
sentence it states. Amended by DR-045, whose waiting plan also counts in the tab title: the
count as written (`Dashboard.Notify.countAsWritten`) cannot hold beside it
(`Dashboard.Notify.count_amended_by_DR_045`), and c4 is proved as amended.

-/
import AutoSEModel.Dashboard.Notify

namespace AutoSE.DR.DR_043

/-- "nothing is raised before the person turns it on and the browser grants it." (DR-043.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Notify.raised_only_when_on_and_granted

/-- "an approval waiting (marked to stay until dismissed); a task finished, or ended without finishing; a task stopped by an error; a queue held." (DR-043.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Notify.raised_for

/-- "the page is hidden or the event is in a session other than the one on screen. An approval is also raised when the page is visible but the window does not have focus" (DR-043.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Notify.raised_only_when_news

/-- "**The tab title counts what waits** — pending approvals plus held queues — as "(2) AutoSE", with notifications on or off." (DR-043.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Notify.title_counts_what_waits

/-- "The server gains nothing: no endpoint, no push service, nothing leaves the machine (DR-029)." (DR-043.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Notify.server_gains_nothing

/-- DR-043 decides: once the person turns them on and the browser grants it, the page raises
desktop notifications for what waits (an approval, kept until dismissed; a finished, unfinished
or failed run; a held queue), only when that is news; the tab title counts what waits, on or
off; and the server gains nothing. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5

/-- **DR-043**, the headline. -/
@[dr_claim "DR-043"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Notify.raised_only_when_on_and_granted, @AutoSE.Dashboard.Notify.raised_for, @AutoSE.Dashboard.Notify.raised_only_when_news, @AutoSE.Dashboard.Notify.title_counts_what_waits, @AutoSE.Dashboard.Notify.server_gains_nothing⟩

end AutoSE.DR.DR_043

