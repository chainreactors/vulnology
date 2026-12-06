def publish(summary_feed, archive_feed, archive, reading):
    destination = archive_feed if archive else summary_feed
    return destination.send(reading)
