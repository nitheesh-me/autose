/-
`inference.stream` (`InferenceSettings.stream`, `src/logic/inference/settings.py`): which request
each chat model's `stream()` sends first.

No Decision Record states the setting; its contract is the settings docstring
(`CODE.stream-false`): "``False`` sends each round as one non-streaming request."
`OpenAICompatibleChatModel.stream` reads the setting and, when it is `False`, sends one ordinary
request through `complete()`. `OllamaChatModel.stream` overrides `stream` with Ollama's native
`/api/chat` reader and always builds its body with `stream=True`.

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

/-- `OllamaChatModel.stream`: `self._request_body(..., stream=True, ...)`; the setting is not
read. -/
@[py_mirror "logic.inference.ollama_chat.OllamaChatModel.stream"]
def ollamaRequest (_setting : Bool) : Request := .streaming

/-- The request a chat model class sends, by its name. -/
def requestOf (cls : String) (setting : Bool) : Request :=
  if cls = "OllamaChatModel" then ollamaRequest setting else openaiRequest setting

/-- The request the provider's chat model sends, given `inference.stream`. -/
def request (provider : String) (setting : Bool) : Request :=
  requestOf ((List.lookup provider providerModels).getD "OpenAICompatibleChatModel") setting

/-- `CODE.stream-false`: "``False`` sends each round as one non-streaming request." On `ollama`,
the default provider, and on `ollama-cloud`, `inference.stream: false` still sends a streaming
request; on `vllm` (and every other OpenAI-compatible provider) it sends a plain one. -/
@[dr_refutes "CODE.stream-false" 109]
theorem ollama_ignores_stream_false :
    Config.defaultProvider = "ollama" ∧ request "ollama" false = .streaming ∧
      request "ollama-cloud" false = .streaming ∧ request "vllm" false = .plain := by
  decide +kernel

end AutoSE.Providers.StreamSetting
