def deliver(worker, inline):
    if inline:
        worker.run()
    else:
        worker.start()
