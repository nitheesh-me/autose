/-
`inference.stream` (`InferenceSettings.stream`, `src/logic/inference/settings.py`): which request
each chat model's `stream()` sends first.

No Decision Record states the setting; its contract is the settings docstring
(`CODE.stream-false`): "``False`` sends each round as one non-streaming request."
`OpenAICompatibleChatModel.stream` reads the setting and, when it is `False`, sends one ordinary
request through `complete()`. `OllamaChatModel.stream` overrides `stream` with Ollama's native
`/api/chat` reader; since #109 it reads the setting too, and when it is `False` hands the round to
the parent's `stream`, which sends one `complete()` (`"stream": false` on `/api/chat`).

The request is abstracted to whether it asks to be streamed. The provider-to-class table is
`SmallModels.providerModels`, which `test_differential_small_models.py` recomputes from
`registry.py`.
-/
import AutoSEModel.Trace
import AutoSEModel.Providers.Config
import AutoSEModel.SmallModels.Claims

namespace AutoSE.Providers.StreamSetting
open AutoSE.SmallModels (providerModels)

/-- What one `stream()` call sends first: a request asking to be streamed (`"stream": true`), or
one plain request (no `stream` field, or `"stream": false`). -/
inductive Request
  | streaming
  | plain
  deriving DecidableEq, Repr, Inhabited

/-- `OpenAICompatibleChatModel.stream`: `if not self._settings.stream`, one `complete()`. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel.stream"]
def openaiRequest (setting : Bool) : Request :=
  if setting then .streaming else .plain

/-- `OllamaChatModel.stream`: `if not self._settings.stream`, the parent's `stream`, so one
`complete()`; otherwise `self._request_body(..., stream=True, ...)` (#109). -/
@[py_mirror "logic.inference.ollama_chat.OllamaChatModel.stream"]
def ollamaRequest (setting : Bool) : Request :=
  if setting then .streaming else openaiRequest setting

/-- `OllamaChatModel.stream` before #109: the setting was not read. -/
def ollamaRequestBefore (_setting : Bool) : Request := .streaming

/-- The request a chat model class sends, by its name. -/
def requestOf (cls : String) (setting : Bool) : Request :=
  if cls = "OllamaChatModel" then ollamaRequest setting else openaiRequest setting

/-- The request the provider's chat model sends, given `inference.stream`. -/
def request (provider : String) (setting : Bool) : Request :=
  requestOf ((List.lookup provider providerModels).getD "OpenAICompatibleChatModel") setting

/-- `CODE.stream-false`: "``False`` sends each round as one non-streaming request." Whatever the
provider, its chat model's `stream()` sends one plain request when the setting is `False`, and a
streaming one when it is `True` (#109). -/
@[dr_claim "CODE.stream-false"]
theorem stream_false_is_plain (provider : String) :
    request provider false = .plain ∧ request provider true = .streaming := by
  unfold request requestOf
  split <;> simp [ollamaRequest, openaiRequest]

/-- Before #109: on `ollama`, the default provider, and on `ollama-cloud`, `inference.stream:
false` still sent a streaming request; on `vllm` it sent a plain one. Kept as the record of the
finding; no longer tagged. -/
theorem ollama_ignores_stream_false_before :
    Config.defaultProvider = "ollama" ∧ ollamaRequestBefore false = .streaming ∧
      (List.lookup "ollama" providerModels) = some "OllamaChatModel" ∧
      (List.lookup "ollama-cloud" providerModels) = some "OllamaChatModel" ∧
      request "vllm" false = .plain := by
  decide +kernel

end AutoSE.Providers.StreamSetting
