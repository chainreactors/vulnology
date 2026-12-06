def show_title():
    return "Paper"


def open_url(caller, url, registration, split):
    if not registration["installed"] or split(url).scheme != registration["scheme"]:
        return None
    if caller not in registration["delivered"]:
        return None
    if registration["gate"] == "listed" and caller not in registration["allowed"]:
        return None
    return show_title()
