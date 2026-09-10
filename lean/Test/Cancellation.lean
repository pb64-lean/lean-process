import Process.Cancellation

open Std.Async

def main : IO Unit := do
  for _ in [:50] do
    let token ← Std.CancellationToken.new
    let waiter ← IO.asTask <| (do
      let choice : Selectable Bool := .case token.selector fun _ => pure true
      Selectable.one #[choice]).block
    while (← token.state.atomically do pure (← get).consumers.isEmpty) do IO.sleep 1
    let callers ← (List.range 20).mapM fun _ =>
      IO.asTask (Process.Cancellation.cancel token .shutdown)
    let mut wins := 0
    for caller in callers do
      if ← IO.ofExcept (← IO.wait caller) then wins := wins + 1
    unless wins == 1 do throw <| IO.userError "cancellation must elect one owner"
    unless ← IO.ofExcept (← IO.wait waiter) do throw <| IO.userError "selector did not wake"
  IO.println "callback-safe cancellation: passed"
