def serve_note(request, effects):
    if request["token"] != effects.session_token(request["user"]):
        return effects.deny("invalid session")
    if request["action"] == "read":
        return effects.read_note(request["user"], request["note"])
    if request["action"] == "write":
        return effects.write_note(request["user"], request["note"], request["text"])
    return effects.deny("unknown action")
