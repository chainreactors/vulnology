def change_required(settings, section, age_days):
    raw = settings.get(section, "max_days")
    if raw == "never":
        return False
    return age_days >= int(raw)


def change_after(settings, section, age_days):
    raw = settings.get(section, "max_days")
    if raw == "never":
        return False
    return age_days > int(raw)
