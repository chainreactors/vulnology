def preview(mode, label, value):
    row = {}
    if mode in ("both", "label"):
        row["label"] = label
    if mode in ("both", "value"):
        row["value"] = value
    return row


def start(version, recovery, label, value, notices):
    mode = "both"
    if version != 2:
        notices.append(version)
        if recovery == "stop":
            return None
        mode = recovery
    return preview(mode, label, value)
